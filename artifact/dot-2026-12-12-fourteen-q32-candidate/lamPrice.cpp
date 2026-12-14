#include <bits/stdc++.h>
using namespace std;
using u8=uint8_t;
using u16=uint16_t;
using u32=uint32_t;
using u64=uint64_t;
constexpr int NP=64, DATA=1<<19;
[[noreturn]] static void fail(const string&s){throw runtime_error(s);}
template<class T> T readbin(FILE*f){T t{};if(fread(&t,sizeof t,1,f)!=1)fail("read");return t;}
template<class T> void putbin(FILE*f,T t){if(fwrite(&t,sizeof t,1,f)!=1)fail("write");}
static FILE* reader(const string&s){auto f=fopen(s.c_str(),"rb");if(!f)fail("read "+s);return f;}
static FILE* writer(const string&s){auto f=fopen(s.c_str(),"wbx");if(!f)fail("write "+s);return f;}
static void finish(FILE*f){if(fclose(f))fail("close");}
using wide=unsigned __int128;
struct Pattern{
   u16 shot=0, rank=0, steps=0, kind=0, finalp=0, finalh=0;
   array<u16,16> care{},flips{};
   array<u16,5> want{};
   auto operator<=>(const Pattern&)const=default;
};
static_assert(sizeof(Pattern)==86);

/* This supplies small hints only. The verified row checker recomputes
   each rank inequality; it does not assume optimality or convergence. */
struct Node{u32 start;u8 count,d,base;};
int main(){
   if(filesystem::file_size("heads.bin")%15)fail("header");
   u32 n=filesystem::file_size("heads.bin")/15;
   if(n>=1U<<25)fail("too many rows");
   vector<u8> prices(n,1);vector<Node> nodes(n);
   vector<u32> edges;edges.reserve(filesystem::file_size("links.bin")/4-2*(n+1));
   vector<u16> costs;
   auto p=reader("patterns.bin");
   for(size_t i=0;i<filesystem::file_size("patterns.bin")/sizeof(Pattern);i++){
      auto a=readbin<Pattern>(p);
      if(a.rank<1||a.rank>63)fail("bad pattern price");
      costs.push_back(a.rank);
   }
   if(fgetc(p)!=EOF)fail("extra pattern bytes");finish(p);
   auto f=reader("links.bin");auto count=readbin<u64>(f)>>55;
   if(count>14)fail("bad initial count");
   vector<u32> first;
   while(count--)first.push_back(readbin<u32>(f));
   for(u32 k=0;k<n;k++){
      auto row=readbin<u64>(f);
      int d=row>>52&7,arity=row>>55;
      if(arity>14)fail("bad degree");
      u32 start=edges.size();
      int cost=max<int>(d+1,costs.at(row&0xfffff));
      while(arity--){
         auto z=readbin<u32>(f);
         if(z>=1U<<25)cost=max<int>(cost,d+costs.at(z-(1<<25)));
         else{if(z>=n)fail("bad tag");edges.push_back(z);}
      }
      nodes[k]={start,u8(edges.size()-start),u8(d),u8(cost)};
   }
   if(fgetc(f)!=EOF)fail("extra links");finish(f);
   for(int i=0;;i++){
      if(i>500)fail("nonconvergence");
      int changed=0;
      for(u32 k=0;k<n;k++){
         auto a=nodes[k];
         int cost=a.base;
         for(u32 j=0;j<a.count;j++)cost=max<int>(cost,a.d+prices[edges[a.start+j]]);
         if(cost>63||cost<prices[k])fail("bad price update");
         if(prices[k]!=cost){changed++;prices[k]=u8(cost);}
      }
      if(i%10==0||!changed)cerr<<"sweep="<<i<<" updates="<<changed<<" sec="<<double(clock())/CLOCKS_PER_SEC<<"\n";
      if(!changed)break;
   }
   auto h=reader("heads.bin");
   for(auto c:prices){
      wide z=0;if(fread(&z,15,1,h)!=1||c>((z>>36)&63))fail("increase");
   }
   finish(h);
   int q=1;
   for(auto x:first)q=max<int>(q,x>>25?costs.at(x-(1<<25)):prices.at(x));
   cout<<"rank="<<q<<" n="<<n<<" edges="<<edges.size()<<"\n";
   auto o=writer("prices.bin");
   if(fwrite(prices.data(),1,n,o)!=n)fail("price output");
   finish(o);
}
