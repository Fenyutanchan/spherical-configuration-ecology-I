"""Instrument original traversal to emit only successful choices or verify the supplied trace."""
from pathlib import Path
import sys
task=sys.argv[1]
s=(Path('../../论文全文/cert/mirror')/dict(zip(['712','715','721','728'],['seven/global.cpp','seven_b/v.cpp','cube/check.cpp','order/compare.cpp']))[task]).read_text()
s='''#include <iostream>
#include <fstream>
#include <algorithm>
#include <vector>
#include <array>
#include <cstdio>
#include <cmath>
#include <iomanip>
#include <cassert>
#include <numeric>
#include <cstdint>
#include <cstdlib>
#include <tuple>
using namespace std;
ifstream hints;ofstream dest;
vector<int> picked;
bool reading;
int take(){int h=hints.get();assert(h>=0);return h;}
void put(int n){assert(0<=n&&n<=255);dest.put(n);}
'''+s.replace('#include <bits/stdc++.h>','').replace('int main()','int original()')
def patch(a,b):
    global s
    assert s.count(a)==1,a
    s=s.replace(a,b)
if task=='712':
    patch('int k=test(p);', '''int tag=reading?take():-1;picked.clear();
 int k=tag==0?0:test(p);
 if(reading)assert(tag==0||tag==k);
 else{put(max(k,0));if(k==8)for(int i:picked)put(i);}''')
    patch('cnt[10-k]++;','if(!reading)cnt[10-k]++;')
    patch('while(last>n','''if(reading){
      int h=take();assert(n<=h&&h<=last);last=h;
      assert((times(slope,last)+intercept).l>tot[last].h);
   }else while(last>n''')
    patch('if(last>n){','picked.push_back(last);if(last>n){')
if task=='715':
    patch('bool check(Box box){','int tag;bool check(Box box){')
    patch('if(check(b))return;', '''tag=reading?take():-1;picked.clear();
    bool accepted=tag!=0&&check(b);
    if(reading)assert(!tag||accepted);
    else if(!accepted)put(0);
    else if(picked.empty())put(1);
    else if(picked.front()>=10)put(picked.front());
    else{put(2);for(int i:picked)put(i);}
    if(accepted)return;''')
    patch('for(auto &o:opts){','for(auto &o:opts){int id=int(&o-opts)+10;if(reading&&id!=tag)continue;')
    patch('++ordinary;', 'picked={id};++ordinary;')
    patch('// Verify all signs','if(reading&&tag>=10)return pure();\\n    // Verify all signs'.replace('\\n','\n'))
    patch('auto T=[&](int e,int x,int t){return test(e,x,t,sp,sy);};','''int id=0,want=reading?take():0;
        auto T=[&](int e,int x,int t){++id;if(reading&&id!=want)return false;
          if(!test(e,x,t,sp,sy))return false;picked.push_back(id);return true;};''')
    patch('if(!ok)return pure();','if(!ok)return !reading&&pure();')
if task=='721':
    patch('int t=eval(P,outer);','''int tag=reading?take():-1;
 int t=tag==0?0:eval(P,outer);
 if(reading)assert(tag==0||tag==-t);
 else put(max(0,-t));''')
if task=='728':
    patch('if(certify(z,target))continue;', '''int tag=reading?take():-1;
  bool ok=tag!=0&&certify(z,target);
  if(reading)assert(tag==int(ok));else put(ok);
  if(ok)continue;''')
if task in ('712','715','728'):s=s.rstrip()[:-1]+'return 0;}\n'
s+='''
int main(int argc,char** argv){
 assert(argc==3);reading=string(argv[1])=="read";
 if(reading){hints.open(argv[2],ios::binary);assert(hints);}
 else{assert(string(argv[1])=="write");dest.open(argv[2],ios::binary);assert(dest);}
 int rc=original();assert(rc==0);
 if(reading)assert(hints.get()==EOF&&hints.eof());
 else{dest.close();assert(dest);}
}
'''
Path(sys.argv[2]).write_text(s)
