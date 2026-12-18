"""Export M729 affine inputs and optional matching old samples, not all old LP checks."""
from pathlib import Path
import sys,subprocess,os
assert __debug__
from read import unpack,check_legacy
repo=Path(__file__).resolve().parents[3];w=repo/'formal/witnesses'
unpack()
check_legacy(Path(sys.argv[1]),Path(sys.argv[2]))
src=Path('m729-export.cpp').resolve();exe=Path('m729-export.exe').resolve()
subprocess.run([sys.executable,str(w/'adaptive.py'),str(src),'729'],check=True)
subprocess.run([sys.executable,str(w/'compact729/normalize.py'),str(src),str(src)],check=True)
s=src.read_text(encoding='utf8')
def rep(x,y):
    global s
    assert s.count(x)==1,x
    s=s.replace(x,y)
rep('bool readBand(const affine*','''ifstream flagsFile("prefix-suffix.mask",ios::binary);
ofstream inputs("box.bin",ios::binary);
int order729=0; bool sample729=false;const bool wantSamples=getenv("SAMPLE729")!=nullptr;
void dump729(const affine &f,bool upper){
  assert(f.v[7]==0);
  for(int i=0;i<8;i++){
    double d=ldexp(i==0?f.b:f.v[i-1],44);
    assert(isfinite(d)&&abs(d)<ldexp(1.,62));
    I n=I(upper?ceil(d):floor(d)); inputs.write((char*)&n,8);
  }
}
bool readBand(const affine*''')
rep('assert(count==1&&verify(t,count,p,ed,a,b,il,ih,L));','assert(count==1);if(sample729)assert(verify(t,count,p,ed,a,b,il,ih,L));')
rep('if(bands%1000==1)','if(sample729)')
rep('int count=byteIn(),a=5;', '''int count=byteIn(),a=5;
    int m=flagsFile.get();assert(0<=m && m<=count);
    if(m){order729++;dump729(z0,true);for(auto &f:dc.ed)dump729(f,false);}''')
rep('int b=peekEnd();','''if(m&&i==count-m)inputs.put(char(a));
       sample729=wantSamples&&m&&order729%1000==1&&i>=count-m;
       int b=peekEnd();''')
rep('cout<<"PASS"','assert(inputs&&flagsFile.peek()==EOF);inputs.close();cout<<"EXPORTED "<<order729')
src.write_text(s,encoding='utf8')
cmd=[str(repo/'.git/cpp/ziglang/zig.exe'),'c++'] if (repo/'.git/cpp/ziglang/zig.exe').exists() else ['clang++']
subprocess.run(cmd+['-std=c++17','-O2','-UNDEBUG','-ffp-contract=off',str(src),'-o',str(exe)],check=True)
os.environ.pop('NORM_OUT',None)
os.environ.pop('SAMPLE729',None)
if '--sample' in sys.argv:os.environ['SAMPLE729']='1'
with Path('old.log').open('w') as f:
    subprocess.run([str(exe),'--check',str(repo/'论文全文/cert/mirror/angles/narrow.tree'),'verify',str(Path(sys.argv[1]).resolve()),str(Path(sys.argv[2]).resolve())],check=True,stdout=f)
print(Path('box.bin').stat().st_size)
