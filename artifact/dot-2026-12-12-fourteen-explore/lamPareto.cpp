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
struct __attribute__((packed)) Entry{
 u64 k;u16 z;
 u64 slot()const{return k>>26;}
 u64 key()const{return slot()>>4;}
 u32 sid()const{return key()>>15;}
 u32 mask()const{return key()&32767;}
 int shot()const{return slot()&15;}
 int left()const{return (k>>10)&65535;}
 int right()const{return ((k&1023)<<6)|(z>>10);}
 int shift()const{return z>>6&15;}
 int rank()const{return z&63;}
 bool same(const Entry&t)const{return k==t.k&&z>>10==t.z>>10;}
 bool operator<(const Entry&t)const{
   if(k!=t.k)return k<t.k;
   if((z>>10)!=(t.z>>10))return z<t.z;
   if(rank()!=t.rank())return rank()<t.rank();
   return shift()>t.shift();
 }
};
static_assert(sizeof(Entry)==10);
struct Dictionary{
 vector<vector<u16>> masks;array<int,15> initial{};
 void load(FILE*f){
   unsigned n=readbin<u32>(f);if(n>65536)fail("count");masks.resize(n);
   for(auto &v:masks){
     unsigned length=readbin<u32>(f);if(length>4096)fail("size");
     int prev=-1;for(unsigned i=0;i<length;i++){int b=readbin<u16>(f);if(b>=4096||prev>=b)fail("bad mask");v.push_back(b);prev=b;}
   }
   for(auto&g:initial){g=readbin<u16>(f);if(g>=int(n))fail("start");}
 }
 bool sup(int a,int b)const{
   if(a==b)return true;
   const auto &x=masks[a],&y=masks[b];
   return x.size()>y.size()&&includes(x.begin(),x.end(),y.begin(),y.end());
 }
} L,R;
u64 suffixes[DATA],original;
void setup(){
 auto f=reader("index.raw");if(readbin<u64>(f)!=0x14a014a0)fail("bad magic");
 original=readbin<u64>(f);
 for(auto&v:suffixes)v=readbin<u64>(f);
 L.load(f);R.load(f);if(fgetc(f)!=EOF)fail("index trailing");finish(f);
}
string name(int p){return "p"+to_string(p);}

u64 total=0,distinct=0,retained=0,actions=0,boards=0,maxA=0,maxB=0,products=0;
u64 sd[64]{},widths[50]{},shifts[16]{};
void trim(int p){
 auto in=reader(name(p)+".raw");auto out=writer(name(p)+".cmp");
 vector<Entry> v;
 auto len=filesystem::file_size(name(p)+".raw");if(len%10||len>80000000)fail("partition");v.resize(len/10);
 if(fread(v.data(),10,v.size(),in)!=v.size())fail("short");finish(in);total+=v.size();
 sort(v.begin(),v.end());
 v.erase(unique(v.begin(),v.end(),[](auto a,auto b){return a.same(b);}),v.end());distinct+=v.size();
 size_t step=0;u64 prev=UINT64_MAX;u64 same=0;
 for(size_t j=0;j<v.size();j=step){
   auto head=v[j];
   if(head.sid()%NP!=p||!suffixes[head.sid()]||!head.shot()||head.shot()>14)fail("bad key");
   if(head.key()!=prev){same=0;prev=head.key();boards++;}
   step=j+1;while(step<v.size()&&v[step].slot()==head.slot())step++;
   actions++;u64 kept=0;
   for(size_t i=j;i<step;i++){
     auto a=v[i];
     if(a.left()>=int(L.masks.size())||a.right()>=int(R.masks.size())||!a.left()||!a.right()||!a.rank())fail("unsupported");
     bool ok=true;
     for(size_t t=j;t<step;t++)if(t!=i&&v[t].rank()<=a.rank()&&L.sup(v[t].left(),a.left())&&R.sup(v[t].right(),a.right())){ok=false;break;}
     if(ok){
       putbin(out,a);kept++;retained++;same++;
       products+=L.masks[a.left()].size()*R.masks[a.right()].size();
       sd[a.rank()]++;shifts[a.shift()]++;
     }
   }
   if(!kept)fail("empty support");
   widths[min(kept,u64(49))]++;maxA=max(maxA,kept);maxB=max(maxB,same);
 }
 finish(out);
}
int main(){
 setup();for(int p=0;p<NP;p++){trim(p);if(p%8==7)cerr<<p<<": "<<total<<" -> "<<distinct<<" -> "<<retained<<"\n";}
 if(total!=original)fail("missing");
 cout<<"total="<<total<<" distinct="<<distinct<<" retained="<<retained<<" actions="<<actions<<" boards="<<boards<<" products="<<products<<" maxA="<<maxA<<" maxB="<<maxB<<"\n";
 for(auto &x:widths)cout<<x<<",";cout<<"\n";for(auto &x:shifts)cout<<x<<",";cout<<"\n";for(auto &x:sd)cout<<x<<",";cout<<"\n";
}

