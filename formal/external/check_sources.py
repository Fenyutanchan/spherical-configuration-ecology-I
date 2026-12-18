"""Check the two conversion proofs and optionally test pinned upstream signatures.

No upstream proof module is compiled here. The extracted theorem types become
explicit local hypotheses of Lean examples. SHA-256 is verified before parsing.
"""
import argparse
import hashlib
from pathlib import Path
import subprocess
import sys
import urllib.request

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))

SEVEN = "https://raw.githubusercontent.com/huwngtran/thomson-n7-lean/25f2fa53119273458cfbb3c4230904bffdd61e53/formal/lean/ThomsonN7/"
EIGHT = "https://raw.githubusercontent.com/lukasliehr/Energy-Minimization-8-Points/51c415bc78d4c3b164e4296d458a9d0e98c3f74d/LeanCode/AllS/ThomsonCompact/Main/"
INPUTS = [
    (SEVEN+"Solution.lean","6545e982abaeb4cae0a906c74ca51cc502621aa2a05783bb8da35d96493cc9ce"),
    (EIGHT+"Bridge.lean","4e8ac2fbecb01089b202a1970d605908d1de1f0bedb29151304b20ca4bc57fd1"),
    (EIGHT+"Final.lean","07e2e128134285bb3b8c5457e6431e175bc11acf9004515dbb21faf7f6a28816"),
]

def get_files(paths):
    for j,(url,sha) in enumerate(INPUTS):
        if paths:
            data = Path(paths[j]).read_bytes().replace(b"\r\n",b"\n")
        else:
            with urllib.request.urlopen(url, timeout=45) as f:
                data=f.read(9_000_000)
        if hashlib.sha256(data).hexdigest()!=sha:
            raise SystemExit("Unexpected digest for "+url)
        yield data.decode("utf8").splitlines()

def excerpt(lines,start,end):
    return "\n".join(lines[start-1:end])

def hypothesis(lines,start,end):
    code=excerpt(lines,start,end).split("theorem ",1)[1].rsplit(":=",1)[0].strip()
    return "("+code+")"

def conversion(file, theorem, namespace):
    body=(HERE/file).read_text(encoding="utf8")
    body=body.split("theorem "+theorem+" : ",1)[1].split("\ntheorem installed",1)[0]
    return body.replace(namespace+".","")

def typecheck_inputs(paths):
    seven, bridge, final=get_files(paths)
    h7="\n    ".join(hypothesis(seven,a,b) for a,b in [(117,117),(17884,17885),(17890,17892)])
    return f"""
open Real
{excerpt(seven,18,40)}
example {h7} :
    Sphere.External.{conversion("BindSeven.lean.in","fromTran","ThomsonN7")}
end ThomsonN7

{excerpt(bridge,18,68)}
example {hypothesis(final,46,51)} :
    Sphere.External.{conversion("BindEight.lean.in","fromCompact","ThomsonCompact.Statement")}
end ThomsonCompact.Statement
"""

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    opts=cli.add_mutually_exclusive_group()
    opts.add_argument("--fetch",action="store_true",help="Download pinned source files in memory")
    opts.add_argument("--sources",nargs=3,metavar=("SOLUTION","BRIDGE","FINAL"))
    args=cli.parse_args()
    txt=(HERE/"Bridges.lean").read_text(encoding="utf8")
    if args.fetch or args.sources:
        txt+=typecheck_inputs(args.sources)
    from build_local import compile_modules,environment
    env=environment()
    deps=[s.split()[1] for s in txt.splitlines() if s.startswith("import Sphere")]
    compile_modules(deps,env)
    res=subprocess.run(["lean","-j4","--stdin"],input=txt,encoding="utf-8",
                       cwd=ROOT,env=env,capture_output=True)
    print(res.stdout, end="")
    print(res.stderr,end="",file=sys.stderr)
    if res.returncode:
        raise SystemExit(res.returncode)
    for target in ("seven_tasks","eight_tasks"):
        required="'Sphere.External."+target+"' depends on axioms: [propext, Classical.choice, Quot.sound]"
        if required not in res.stdout.splitlines():
            raise SystemExit("Unexpected axiom report for "+target)
    print("Conditional conversion proofs passed.")
    if args.fetch or args.sources:
        print("Both original upstream signatures fit as hypotheses. Upstream proofs were not replayed.")

if __name__=="__main__":
    main()
