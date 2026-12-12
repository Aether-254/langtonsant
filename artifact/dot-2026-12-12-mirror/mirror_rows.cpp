// Untrusted south-launch reachability generator. Every transition of every
// resulting row will be rechecked in Lean's kernel.
#include <array>
#include <cstdint>
#include <iostream>
#include <iomanip>
#include <fstream>
#include <algorithm>
#include <unordered_map>
#include <deque>
#include <cassert>
using namespace std;
using M=array<uint16_t,16>;
struct H {
size_t operator()(const M& m) const {
  uint64_t h=0x14650fb0739d0383ull;
  for(int i=0;i<16;i++)h=(h^m[i])*0x100000001b3ull;
  return h;
}};
bool seed(const M& m,int x,int h){
  if(h!=7||x>=13)return false;
  if(m[x]!=1695||m[x+1]!=1422||m[x+2]!=1992||m[x+3]!=1632)return false;
  for(int k=x+4;k<16;k++)if(m[k])return false;
  return true;
}

struct Answer{int tag,peak,pairs,h;};
Answer replay(M&m,int h){
 int x=0,peak=0,d=1;
 for(int k=0;k<220;k++){
   if(x<0)return {0,peak,k,h};
   if(x>10)return {3,peak,k,h};
   if(h<0||h>10)return {1,peak,k,h};
   if(d==1&&seed(m,x,h))return {2,peak,k,h};
   int v=d*(1-2*((m[x]>>h)&1));m[x]^=1<<h;h+=v;
   if(h<0||h>10)return {1,peak,k,h};
   d=v*(2*((m[x]>>h)&1)-1);m[x]^=1<<h;
   h+=d;x+=d;peak=max(peak,x);
   if(x>10)return {3,peak,k+1,h};
   if(h<0||h>10)return {1,peak,k+1,h};
 }
 return {4,peak,220,h};
}
struct Row{
 M z{};
 int tag[6]={},target[6]={};
 array<array<uint64_t,32>,6> L{};
};
deque<Row> rows;
unordered_map<M,int,H> idx;
deque<uint32_t> nextQ;
uint64_t states[6]={},tags[3]={};
int peak=0,pairs=0;
int intern(const M&z){
 auto p=idx.emplace(z,rows.size());
 if(p.second){rows.emplace_back();rows.back().z=z;}
 return p.first->second;
}
void add(int i,int l,int a){
 assert(i<(1<<18)&&l>=0&&l<6&&a>=0&&a<2048);
 auto &b=rows[i].L[l][a/64];uint64_t mask=uint64_t(1)<<(a%64);
 if(b&mask)return;
 b|=mask;nextQ.push_back((i<<14)|(l<<11)|a);states[l]++;
}
void left(int i,int a,int h,int d){
 int v=d*(2*((a>>h)&1)-1);a^=1<<h;h+=v;
 if(h<0||h>10)return;
 d=v*(1-2*((a>>h)&1));a^=1<<h;h+=d;
 if(h>=0&&h<=10)add(i,d>0?(h+1)/2:0,a);
}
int main(int argc,char**argv){
 if(argc!=2)return 2;
 add(intern(M{}),0,2047);
 while(!nextQ.empty()){
   auto q=nextQ.front();nextQ.pop_front();
   int i=q>>14,l=(q>>11)&7,a=q&2047;
   if(!l){for(int h=1;h<=9;h+=2)left(i,a,h,1);continue;}
   auto &r=rows[i];
   if(!r.tag[l]){
     M m=r.z;auto res=replay(m,2*l-1);
     assert(res.tag>=0&&res.tag<=2);tags[res.tag]++;
     peak=max(peak,res.peak);pairs=max(pairs,res.pairs);
     if(res.tag==0){
       assert(0<=res.h&&res.h<=10&&res.h%2);
       r.tag[l]=res.h;r.target[l]=intern(m);
     }else r.tag[l]=-res.tag;
   }
   if(r.tag[l]>0)left(r.target[l],a,r.tag[l],-1);
 }
 ofstream out(argv[1]);out<<hex<<setfill('0');
 for(auto &r:rows){
   // Encode the 16 11-bit fields in groups of four.
   for(int j=12;j>=0;j-=4){
     uint64_t w=0;
     for(int k=j+3;k>=j;k--)w=(w<<11)+r.z[k];
     out<<setw(11)<<w;
   }
   for(auto &lane:r.L){
     out<<' ';int j=31;while(j>0&&!lane[j])j--;
     out<<lane[j];while(j-->0)out<<setw(16)<<lane[j];
   }
   for(int j=1;j<=5;j++)out<<' '<<r.target[j];
   out<<'\n';
 }
 if(!out)return 3;
 cout<<"rows "<<rows.size()<<" states ";for(auto n:states)cout<<n<<" ";
 cout<<" replayTags ";for(auto n:tags)cout<<n<<" ";
 cout<<" peak "<<peak<<" pairs "<<pairs<<"\n";
}
