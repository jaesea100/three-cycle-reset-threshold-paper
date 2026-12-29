"""Check the paper's proof interfaces against a fresh Lean build."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import shutil
import tempfile

root = Path(__file__).resolve().parent.parent
sources = {p.stem: p for p in (root / "proofs").glob("*.lean")}
for name in ("Paper", "Sink"):
    sources[name] = root / "research" / (name + ".lean")
lean = os.environ.get("LEAN", "lean")
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--statements", type=Path, help="Save Lean #check and #print axioms output")
args = parser.parse_args()
version = subprocess.check_output([lean, "--version"], text=True)
print(version, end="", flush=True)
if not version.startswith("Lean (version 4.19.0,"):
    raise RuntimeError("Expected Lean 4.19.0")
built = set()

with tempfile.TemporaryDirectory() as directory:
    env = dict(os.environ, LEAN_PATH=directory)
    def build(name):
        if name in built or name in {"Init", "Std", "Lean"}:
            return
        path = sources[name]
        for dep in re.findall(r"^import\s+(\w+)", path.read_text(), re.M):
            build(dep)
        print("Checking", name, flush=True)
        subprocess.run([lean, "-t0", "-j2", "-DwarningAsError=true",
                        "-o", str(Path(directory) / (name + ".olean")), path.name],
                       cwd=path.parent, env=env, check=True)
        built.add(name)
    build("Paper")
    if len(built) != 105:
        raise RuntimeError("Unexpected paper dependency count")
    exe = shutil.which(lean)
    if exe is None:
        raise FileNotFoundError(lean)
    env["PATH"] = str(Path(exe).resolve().parent) + os.pathsep + env["PATH"]
    subprocess.run([lean, "-t0", "-j2", "--run", "Replay.lean", "Paper"],
                   cwd=root, env=env, check=True)
    print("Checked", len(built), "modules.", flush=True)
    statements = subprocess.run(
        [lean, "-DwarningAsError=true", "research/Statements.lean"],
        cwd=root, env=env, text=True, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT)
    print(statements.stdout, end="", flush=True)
    statements.check_returncode()
    if args.statements:
        args.statements.write_text(statements.stdout)
