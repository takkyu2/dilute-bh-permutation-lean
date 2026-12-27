#!/usr/bin/env python3
"""Build once on Linux and bind the proof, statement, and audit sources to a manifest."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time


ROOT = Path(__file__).resolve().parents[1]
REPORT = Path("docs/verification")
AX = ["propext", "Classical.choice", "Quot.sound"]
PERSON = {"name": "Kou Misaki", "github": "takkyu2", "orcid": "0009-0002-7439-7066"}
GOALS = [
    ("Dilute.named_probability", "L N g β hg hβ"),
    ("Dilute.two_names", "hL hg hβ i j ne"),
    ("Dilute.diffusion_examples", "g hg b hb"),
    ("Dilute.B13", "(copyRun r) h"),
    ("Dilute.stick_partition", ""),
    ("Dilute.short_long", "(copyRun r) h b hb k"),
    ("Dilute.distance_from_uniform", "(copyRun r) h b hb"),
    ("Dilute.deleting_names", "e π"),
    ("Dilute.induced_uniform", "(copyRun r) h"),
    ("Dilute.below_diffusion", ""),
    ("Dilute.canonical_trace", "L N g β"),
    ("Dilute.ideal_cycles", "L hβ π"),
    ("Dilute.zero_temperature", "L N hg"),
    ("Dilute.diffusion_cycles", "(copyRun r) a"),
    ("Dilute.K10", "a k hε"),
    ("Dilute.K11_pair", "a hε"),
    ("Dilute.K11_ranked", "a hn f"),
    ("Dilute.K12", "G Θ k hε"),
    ("Dilute.K12_pair", "G Θ"),
    ("Dilute.power_example", ""),
    ("Dilute.finite_gap", "ht"),
    ("Dilute.thermal_diffusion", "a"),
]
NAMES = [name for name, _ in GOALS]
SLOT = " := by sorry"
FILES = [
    ".github/workflows/palomar-preflight.yml",
    ".gitignore", "LICENSE", "CITATION.cff", "lean-toolchain", "lakefile.toml",
    "lake-manifest.json", "comparator.json", "formalization.yaml", "scripts/check.py",
    "scripts/verify.sh", "scripts/compare.sh", "scripts/examples.py",
]
PINS = {
    "Challenge.lean": "7ce2acecf6743b8eb0bd1fe98e4dc1fd26494cd6e9667db25b367bdb4fa501f7",
    "LICENSE": "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30",
    "lakefile.toml": "9e8238d2ae3dc838c1b84735727cf5a52ddaae01d81a45f0e63eb0a44f92c39b",
    "lake-manifest.json": "7fcfc5cd19806027d31ff3e3eadb52d72f44c8707efddeb01bf6a63e671b55fc",
}

BAN = re.compile(r"\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|partial\s+def|opaque|"
                 r"implemented_by|extern|run_tac|run_elab|elab|macro|initialize|"
                 r"builtin_initialize|add_decl|unseal|include_str)\b|#(eval|reduce|compile|check|print)\b")


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def read(path):
    return Path(path).read_text(encoding="utf-8")


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def manifest(files):
    return "".join(f"{sha(p)}  {p.as_posix()}\n" for p in sorted(files, key=lambda p: p.as_posix()))


def json_file(path):
    def unique(items):
        fields = dict(items)
        require(len(fields) == len(items), f"Duplicate field in {path}")
        return fields
    return json.loads(read(path), object_pairs_hook=unique)


def release():
    for directory, folders, files in os.walk("."):
        folders[:] = sorted(f for f in folders if f not in (".git", ".lake", "__pycache__"))
        for f in [*folders, *files]:
            p = Path(directory, f)
            require(not p.is_symlink(), f"Unexpected link {p}")
        for f in sorted(files):
            if f not in (".git", ".DS_Store"):
                p = Path(directory, f)
                require(p.is_file(), f"Unexpected path {p}")
                yield p


def imports(code):
    return re.findall(r"^(?:public )?import(?: all)? (\S+)\s*$", code, re.M)


def check_metadata(cfg):
    meta = json_file("formalization.yaml")
    project = meta["project"]
    require(meta["version"] == "v0.4" and project["license"] == "Apache-2.0"
            and project["authors"] == [PERSON]
            and project["responsible_maintainers"] == [PERSON]
            and 0 < len(project["name"]) <= 300
            and 0 < len(project["description"]) <= 10000,
            "Unexpected project metadata")
    require(meta["repository"] == {"role": "substantive-development"}, "Unexpected repository role")
    require(meta["alignment"] == {"targets": cfg["theorem_names"]}, "Alignment target mismatch")
    methods = meta["automation"]["methods"]
    require(len(methods) == 1 and methods[0].get("method") == "agent"
            and methods[0].get("framework") == "OpenAI Codex",
            "Unexpected automation metadata")
    first, *refs = meta["sources"]
    require(first["relationship"] == "adapts" and first["type"] == "paper"
            and first.get("authors") == [PERSON],
            "Unexpected adapted source provenance")
    require(refs and all(
        ref["relationship"] == "background" and ref["type"] in ("paper", "book")
        and ref["authors"] and all(isinstance(a, dict) and a.get("name") for a in ref["authors"])
        for ref in refs), "Invalid background references")
    related = meta.get("related_formalizations", [])
    require(related and all(
        isinstance(r, dict) and isinstance(r.get("id"), str) and r["id"].startswith("https://")
        and isinstance(r.get("relationship"), str) and r["relationship"].strip()
        for r in related), "Invalid related_formalizations metadata")
    require(meta["review"]["status"] == "self-assessed", "Unexpected review status")
    status = meta["status"]
    require(status["axioms"] == AX and status["sorry_count"] == status["sorry_in_definitions"] == 0,
            "Declaration metadata mismatch")
    results = [dict(declaration=name, file="Solution.lean", sorry_count=0, axioms=AX,
                    comparator_config="comparator.json", literature_dependencies=[]) for name in NAMES]
    require(status["main_results"] == results, "Wrong main results")
    cff = read("CITATION.cff")
    require(f'title: "{project["name"]} (Lean 4 Formalization)"' in cff
            and 'repository-code: "https://github.com/takkyu2/dilute-bh-permutation-lean"' in cff
            and "license: Apache-2.0" in cff
            and f'https://orcid.org/{PERSON["orcid"]}' in cff,
            "Citation metadata mismatch")


def scan():
    for p, digest in PINS.items():
        require(sha(p) == digest, f"Changed pin {p}")
    require(read("lean-toolchain").strip() == "leanprover/lean4:v4.36.0", "Wrong toolchain")
    cfg = json_file("comparator.json")
    require(cfg == dict(challenge_module="Challenge", solution_module="Solution",
                        theorem_names=NAMES, permitted_axioms=AX), "Unexpected comparator settings")
    check_metadata(cfg)
    code = read("Challenge.lean")
    require(len(code.splitlines()) <= 300 and len(code.encode()) <= 32768, "Statement size")
    require(imports(code) == ["Mathlib"], "Challenge must be independent")
    for p in ("Challenge.lean", "Solution.lean"):
        require(["Dilute." + n for n in re.findall(r"^theorem (\S+)", read(p), re.M)] == NAMES,
                f"Unexpected theorem order in {p}")
    require(code.count(SLOT) == len(NAMES), "Statement slot count")
    registry = read("scripts/Interface.lean").split("let model : Array Name := #[")[1].split("]")[0]
    models = re.findall(r"^(?:abbrev|def|structure) (\S+)", code, re.M)
    labels = re.findall(r"\x60Dilute\.([\w.]+)", registry)
    require(sorted(labels) == sorted(models), "Named model coverage")
    require(re.findall(r"^#print axioms (\S+)$", read("Axioms.lean"), re.M) == NAMES,
            "Axiom inventory")
    paths = list(release())
    size = sum(p.stat().st_size for p in paths)
    require(size <= 500*2**20, "Release exceeds 500 MiB")
    files = sorted(p for p in paths if p.suffix == ".lean")
    expected = [Path(n) for n in ["Challenge.lean", "Solution.lean", "Axioms.lean",
                                   "scripts/Interface.lean"]]
    proof = [Path("Solution.lean"), *Path("Gas").glob("*.lean"), *Path("BH").glob("*.lean")]
    require(len(files) == 369 and set(files) == set(proof + expected), "Unexpected source inventory")
    graph = {}
    for p in files:
        text = read(p)
        require(text.startswith("module\n") and len(text.splitlines()) <= 10000, f"Bad module {p}")
        if p.name == "Challenge.lean":
            text = text.replace(SLOT, "")
        if p.name == "Axioms.lean":
            text = text.replace("#print axioms ", "")
        match = BAN.search(text)
        require(not match, f"Forbidden token in {p} at {match}")
        if p in proof:
            ds = imports(text)
            require(ds and all(n == "Mathlib" or n.startswith(("Gas.", "BH.")) for n in ds),
                    f"Import {p}")
            graph[".".join(p.with_suffix("").parts)] = set(ds) - {"Mathlib"}
    reach = {}
    while len(reach) < len(graph):
        ready = [p for p in graph if p not in reach and graph[p] <= reach.keys()]
        require(ready, "Missing module or import cycle")
        for p in ready:
            reach[p] = graph[p].union(*(reach[q] for q in graph[p]))
    require(reach["Solution"] == graph.keys() - {"Solution"}, "Unreachable proof source")
    longest = max((len(read(p).splitlines()), str(p)) for p in files)
    lean_rows = manifest(files)
    input_rows = manifest(files + list(map(Path, FILES)))
    print(f"Project snapshot {len(paths)} files, {size} bytes, {len(files)} Lean files. Longest {longest}.")
    print(f"Challenge {len(code.splitlines())} lines, {len(code.encode())} bytes,"
          f" {len(models)} model declarations, {len(NAMES)} targets.")
    print(f"Solution import closure {len(graph)} modules. No solution holes or forbidden tokens.")
    print(f"lean-sha256        {hashlib.sha256(lean_rows.encode()).hexdigest()}")
    print(f"inputs-sha256      {hashlib.sha256(input_rows.encode()).hexdigest()}")
    return sorted(graph), input_rows


def official():
    # Only the static schema, source, and comparator configuration checks.
    # The script never invokes the submission service or its kernel suite.
    sys.path.insert(0, "/opt/palomar/PalomarSubmission")
    from scripts.submission_contract import load_formalization_metadata
    from scripts.source_requirements import source_issues
    from scripts.verify_submission import load_comparator_config
    meta = load_formalization_metadata(Path("formalization.yaml"))
    cfg = load_comparator_config(Path("comparator.json"))
    require(cfg["theorem_names"] == meta["alignment"]["targets"] == NAMES,
            "Palomar registry mismatch")
    for p in release():
        if p.suffix == ".lean":
            issues = source_issues(read(p), str(p))
            require(not issues, f"Palomar source issues in {p}: {issues}")
    print("Palomar metadata, source requirements and submitted comparator configuration accepted.")


def restatement():
    # Preserve the separate Run type in the new namespace. Convert it by its
    # four data fields, with no assumptions and no proof fields.
    src = read("Challenge.lean").replace("public import Mathlib",
                                        "public import Mathlib\npublic import Solution")
    src = src.replace("namespace Dilute\n", "namespace Restated\n")
    src = src.replace("end Dilute\n", "end Restated\n")
    src = src.replace("def Run.distribution",
                      "def copyRun (r : Run) : Dilute.Run := ⟨r.L,r.N,r.g,r.β⟩\n\ndef Run.distribution")
    for name, args in GOALS:
        src = src.replace(SLOT, (" :=\n  " + name + " " + args).rstrip(), 1)
    require(SLOT not in src and not BAN.search(src), "Invalid restatement")
    names = ["Restated." + n.split(".")[1] for n in NAMES]
    src += "\nset_option pp.fullNames true\n\n" + "".join("#print axioms " + n + "\n" for n in names)
    return src, names


def capture(*cmd):
    return subprocess.check_output(cmd, encoding="utf-8").strip()


def expected_axioms(text, names):
    found = []
    for line in re.sub(r",\n[ \t]+", ", ", text).splitlines():
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]+)\]", line)
        require(match and sorted(match[2].split(", ")) == sorted(AX), f"Axiom report: {line}")
        found.append(match[1])
    require(found == names, f"Wrong axiom coverage {found}")


def run_job(cmd, env):
    started = time.monotonic()
    result = subprocess.run(cmd, env=env, encoding="utf-8",
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return result.returncode, result.stdout, time.monotonic() - started


def checks(work, graph):
    env = os.environ.copy()
    env["LEAN_PATH"] = capture("lake", "env", "printenv", "LEAN_PATH")
    project = (ROOT / ".lake/build/lib/lean").resolve()
    paths = [Path(p).resolve() for p in env["LEAN_PATH"].split(os.pathsep)]
    for name in [*graph, "Challenge"]:
        obj = Path(*name.split(".")).with_suffix(".olean")
        require([p for p in paths if (p / obj).exists()] == [project], f"Missing or shadowed {name}")
    lib = Path(capture("lean", "--print-prefix"), "lib/lean/libLake_shared.so")
    src, names = restatement()
    (work/"Restated.lean").write_text(src, encoding="utf-8")
    (work/"modules.txt").write_text("\n".join(graph), encoding="utf-8")
    lean = ["lean", "-j1", "-DautoImplicit=false", "-Dpp.unicode.fun=true"]
    jobs = [
        ("public proofs", [*lean, "Axioms.lean"], NAMES),
        ("application to independent restatements", [*lean, str(work/"Restated.lean")], names),
        ("full declaration audit", ["lean", "-j1", f"--load-dynlib={lib}", "--run",
            "scripts/Interface.lean", "comparator.json", str(work/"modules.txt")], None),
        ("finite examples", ["python3", "-B", "scripts/examples.py"], None),
    ]
    with ThreadPoolExecutor(max_workers=int(os.environ["JOBS"])) as pool:
        tasks = [pool.submit(run_job, cmd, env) for _, cmd, _ in jobs]
        for (label, _, axioms), task in zip(jobs, tasks):
            status, output, elapsed = task.result()
            print(f"== {label} ({elapsed:.2f} s) ==")
            print(output, end="")
            require(not status and "warning:" not in output.lower(), f"Check failed in {label}")
            if axioms is not None:
                expected_axioms(output, axioms)


def build(graph, hashes):
    threads = ("LEAN_NUM_THREADS LEAN_IMPORT_WORKERS OMP_NUM_THREADS OPENBLAS_NUM_THREADS "
               "MKL_NUM_THREADS VECLIB_MAXIMUM_THREADS BLIS_NUM_THREADS NUMEXPR_NUM_THREADS")
    require(all(os.environ.get(t) == "1" for t in threads.split()) and
            os.environ.get("JOBS") in {"1", "2", "3", "4"} and
            os.environ.get("PYTHONHASHSEED") == "0" and not os.environ.get("LEAN_PATH"),
            "Run VERIFY_JOBS=4 scripts/verify.sh")
    print("One thread per worker, PYTHONHASHSEED=0, audit jobs", os.environ["JOBS"])
    lean = capture("lean", "--version")
    print(lean)
    require("version 4.36.0," in lean, "Wrong compiler version")
    print(capture("lake", "--version"))
    for dep in json_file("lake-manifest.json")["packages"]:
        path = Path(".lake/packages", dep["name"])
        require(capture("git", "--no-optional-locks", "-C", str(path), "rev-parse", "HEAD")
                == dep["rev"], f"Dependency revision {path}")
        print(dep["name"], dep["rev"])
    lake = ["lake", "--no-cache", "--no-ansi"]
    subprocess.run([*lake, "--no-build", "build", "Mathlib"], check=True)
    work = Path(tempfile.mkdtemp(prefix="verify-", dir=".lake")).resolve().relative_to(ROOT)
    old = Path(".lake/build")
    if old.exists():
        require(not old.is_symlink(), "Symlink for project build")
        if (old/"lib/lean/Solution.olean").exists():
            old.rename(work/"preexisting")
            print("Previous build preserved separately. Rebuilding the project from source.")
        else:
            print("Resuming an interrupted build with Lake dependency tracing.")
    started = time.monotonic()
    print("== lake --no-cache --no-ansi build Challenge Solution ==")
    issues = []
    with subprocess.Popen([*lake, "build", "Challenge", "Solution"], encoding="utf-8",
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as proc:
        for line in proc.stdout:
            print(line, end="")
            if "warning:" in line.lower():
                m = re.search(r"Challenge\.lean:(\d+):\d+: (?:warning: )?declaration uses .sorry.", line)
                issues.append(int(m[1]) if m else -1)
        rc = proc.wait()
    require(rc == 0, f"Lake build failed with code {rc}")
    expected = [i for i, l in enumerate(read("Challenge.lean").splitlines(), 1)
                if l.startswith("theorem ")]
    require(sorted(issues) == expected, "Unexpected warnings or missing statement slots")
    print(f"Project build {time.monotonic() - started:.2f} s.")
    checks(work, graph)
    require(manifest([Path(line[66:]) for line in hashes.splitlines()]) == hashes,
            "Input changed during audit")
    (REPORT/"sources.sha256").write_text(hashes, encoding="utf-8")
    print("Single-pass build, local audits and exact finite checks passed.")


def main():
    os.chdir(ROOT)
    graph, hashes = scan()
    if sys.argv[1:] == ["--manifest"]:
        require(read(REPORT/"sources.sha256") == hashes, "Manifest mismatch")
        print("All proof and verification inputs match.")
        return
    require(len(sys.argv) == 1 or sys.argv[1:] == ["--preflight"],
            "usage: scripts/check.py [--manifest | --preflight]")
    official()
    if len(sys.argv) == 1:
        build(graph, hashes)


if __name__ == "__main__":
    main()
