"""Generate adaptive M723/M729 comparisons using the original tree and height hints."""
from pathlib import Path
import sys,subprocess
root=Path(__file__).resolve().parents[1]
out=Path(sys.argv[1]).resolve()
task=sys.argv[2]
assert task in ('723','729')
subprocess.run([sys.executable,'generate.py',str(out),task],cwd=root/'m723',check=True)
s=out.read_text(encoding='utf8')
def patch(a,b):
    global s
    assert s.count(a)==1,a
    s=s.replace(a,b)
patch('void byteOut(U v){wr.put(char(v&255));}', '''vector<unsigned char> trial;
bool inTrial=false;
void byteOut(U v){if(inTrial) trial.push_back(v&255);else wr.put(char(v&255));}''')
patch(' hist[p]++;bands++;raysUsed+=count;', ' if(!inTrial){hist[p]++;bands++;raysUsed+=count;}')
patch('void saveBand(', 'bool saveBand(')
patch('record(t,count,p,a,b);return;', 'record(t,count,p,a,b);return true;')
patch('cerr<<"unresolved "<<bands<<" "<<a<<" "<<b<<endl;abort();','return false;')
patch('if(u<0)saveBand(z,ed,a,b,il,ih,L);','if(u<0)return saveBand(z,ed,a,b,il,ih,L);')
patch('(!b?40:(a==b?16:10))','(!b?40:(a==b?32:14))')
first=s.index(' if(!dc.cube&&!dc.band')
last=s.index(' proposal=t;trials',first)
s=s[:first]+"""
 // One count byte per leaf. All endpoints are inclusive. Zero ends at infinity.
 if(replay){
    int count=byteIn(),a=5;assert(count>0&&count<=60);
    for(int i=0;i<count;i++){
       int b=peekEnd();
       if(i+1==count)assert(b==(dc.cube?63:0));
       else assert(b>0);
       assert(a<=64 && (b==0||(a<=b&&b<=63)));
       assert(dc.band(a,b,j0,j1,z0));
       a=b+1;
    }
 }else{
    inTrial=true;
    vector<unsigned char> data;
    auto attempt=[&](int a,int b){
       trial.clear();
       return dc.band(a,b,j0,j1,z0);
    };
    int count=0;
    for(int a=5;;){
       ++count;
       if(attempt(a,dc.cube?63:0)){
          data.insert(data.end(),trial.begin(),trial.end());
          break;
       }
       int l=a-1,h=64;
       vector<unsigned char> best;
       while(l+1<h){
          int mid=(l+h)/2;
          if(attempt(a,mid)){l=mid;best=trial;}
          else h=mid;
       }
       if(l<a){
          // Restore the original successful partition, putting the tail last.
          data.clear();count=0;
          auto span=[&](auto&& self,int x,int y)->void{
             if((x==y||!(hints[policy]&(1ull<<((x+y)/2-6))))&&attempt(x,y)){
                data.insert(data.end(),trial.begin(),trial.end());++count;return;
             }
             assert(x<y);
             self(self,x,(x+y)/2);self(self,(x+y)/2+1,y);
          };
          span(span,5,5);span(span,6,8);span(span,9,14);span(span,15,24);span(span,25,63);
          if(!dc.cube){assert(attempt(64,0));data.insert(data.end(),trial.begin(),trial.end());++count;}
          break;
       }
       data.insert(data.end(),best.begin(),best.end());
       if(l==63&&dc.cube)break;
       a=l+1;
    }
    inTrial=false;
    byteOut(count);
    wr.write((char*)data.data(),data.size());
    bands+=count;
 }
"""+s[last:]
out.write_bytes(s.encode())
