"""Cross-check the actual Lean search against an independent Python enumeration.

This is an optional implementation check. No evaluated table is imported by
any proof or recorded as an accepted theorem.
"""
from collections import Counter
from pathlib import Path
import json, subprocess
from build_local import compile_modules, environment
from external.check_tammes import generate, inspect, REPS, parse, require

ROOT=Path(__file__).resolve().parent

def canonical(table):
    return tuple(tuple(sorted(row)) for row in table)

def main():
    env=environment()
    compile_modules(['SphereTasks.Part1TamGraph'],env)
    queries=['import SphereTasks.Part1TamGraph','open Sphere.Tasks.Coding']
    keys=[(k,f) for k in range(4,9) for f in range(k+1) if (k-f)%2==0]
    for k,f in keys:
        queries.append(f'#eval IO.println (reprStr (tableSearch {k} {f} {k}))')
    for label in REPS:
        queries.append(f'#eval IO.println (reprStr (rows .g{label}))')
    res=subprocess.run(['lean','-j4','--stdin'],input='\n'.join(queries)+'\n',
        cwd=ROOT,env=env,encoding='utf8',stdout=subprocess.PIPE,timeout=300)
    if res.returncode:
        raise SystemExit(res.stdout)
    decoder=json.JSONDecoder()
    data=res.stdout.strip()
    def get():
        nonlocal data
        value,stop=decoder.raw_decode(data)
        data=data[stop:].lstrip()
        return value
    generated={k:list(generate(k)) for k in range(4,9)}
    pre=post=0
    for k,f in keys:
        actual=get()
        expected=[a for a in generated[k] if sum(len(row)==4 for row in a)==f]
        require(Counter(map(canonical,actual))==Counter(map(canonical,expected)),('tableSearch',k,f))
        eligible=sum(inspect(a) is not None for a in expected)
        print(f'active={k}, degree4={f}: {len(actual)} -> {eligible}')
        pre+=len(actual)
        post+=eligible
    for code,rows in REPS.items():
        require(canonical(get())==canonical(parse(rows)),code)
    require(not data and (pre,post,len(REPS))==(86,62,16),'Unexpected tables')
    print('Lean and Python agree on all 86 initial tables and 16 representative graphs.')
    print('62 tables survive the Python marked-pair test. No proof credit.')
if __name__=='__main__':main()
