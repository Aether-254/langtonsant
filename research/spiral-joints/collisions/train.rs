// Collisions of defects on one long wall of V (local model). Layout and restart rule as in the repo's
// corners/multi_lap/collide.py; simulator written again in Rust. Single thread.
// ./train WORDDIR MODE SECONDS   MODE = control | match | pairs | tri | quad
use std::{fs,env,collections::BTreeMap,time::Instant};
const VS:&str="RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"; const S:i32=3000; const H:i32=1500;
const D:[(i32,i32);4]=[(0,1),(1,0),(0,-1),(-1,0)];
type W=Vec<bool>; // true = L = black
fn rd(s:&str)->W{s.bytes().map(|c|c==b'L').collect()}
fn disp(w:&W)->(i32,i32){let(mut x,mut y,mut h)=(0,0,0usize);for &c in w{h=(h+if c{3}else{1})&3;x+=D[h].0;y+=D[h].1}assert!(h==0);(x,y)}
struct K{w:[W;2],off:[i32;2],v:i32,dx:[i32;2]}
#[derive(Clone,Debug)] struct O{k:usize,p:usize,g:i32}
struct Sim{g:Vec<u8>,now:Vec<u8>,w:W,v:W}
#[derive(Debug,Clone)] enum T{V(usize),P(usize)}
fn idx(x:i32,y:i32)->usize{((y+H)*S+x+H) as usize}
struct R{res:&'static str,lap:usize,first:Vec<(usize,usize)>,hist:Vec<Vec<(usize,usize)>>,end:(i32,i32)}
fn toks(w:&W,v:&W)->Vec<T>{let v3=[&v[..],&v[..],&v[..]].concat();let mut r=vec![];let mut i=0;let mut s=0;
 while i+96<=w.len(){if w[i..i+96]==v3[..]{r.push(T::P(i-s));let mut j=i;while j+32<=w.len()&&w[j..j+32]==v[..]{j+=32}r.push(T::V((j-i)/32));i=j;s=j}else{i+=1}}r}
fn pieces(t:&[T])->Vec<(usize,usize)>{let mut r=vec![];for i in 0..t.len(){if let T::P(n)=t[i]{if n>0{if let Some(T::V(k))=t.get(i+1){r.push((n,*k))}}}}r}
impl Sim{
 fn run(&mut self,ks:&[K],o:&[O],kp:usize,m_max:usize)->Option<R>{
  let mut c=vec![0;o.len()];let mut x=0;
  for(i,a)in o.iter().enumerate(){x-=4*a.g;c[i]=x-ks[a.k].off[a.p];x+=ks[a.k].dx[a.p]}
  let l=o.len()-1;let sh=-c[l]-ks[o[l].k].off[o[l].p];for a in c.iter_mut(){*a+=sh}
  let a=c[0]+ks[o[0].k].off[o[0].p];let x0=a+4*((1100-a).div_euclid(4));
  let mut ws=vec![];
  for m in 0..kp{let mut x=x0-6*m as i32;let mut w=vec![];
   for(i,b)in o.iter().enumerate(){let k=&ks[b.k];let t=(m+b.p)%2;let a=c[i]+k.v*m as i32+k.off[t];
    if (x-a).rem_euclid(4)!=0||x<a{return None} for _ in 0..(x-a)/4{w.extend_from_slice(&self.v)} w.extend_from_slice(&k.w[t]);x=a+k.dx[t]}
   for _ in 0..(1000+x)/4-2*m as i32{w.extend_from_slice(&self.v)} ws.push(w)}
  self.g.iter_mut().for_each(|c|*c=0);self.now.iter_mut().for_each(|c|*c=2);
  for(m,w)in ws.iter().enumerate(){let(mut x,mut y,mut h)=(x0-6*m as i32,2*m as i32,0usize);
   for &b in w{let i=idx(x,y);if self.now[i]==2{self.g[i]=b as u8}else if self.now[i]!=b as u8{return None}self.now[i]=!b as u8;h=(h+if b{3}else{1})&3;x+=D[h].0;y+=D[h].1}}
  let mut hist:Vec<Vec<(usize,usize)>>=vec![];
  for m in 0..m_max{let(mut x,mut y,mut h)=(x0-6*m as i32,2*m as i32,0usize);self.w.clear();
   while x> -940+8*m as i32{let k=self.w.len();let i=idx(x,y);let b=if k<96{self.v[k%32]}else{self.g[i]==1};self.g[i]=!b as u8;self.w.push(b);h=(h+if b{3}else{1})&3;x+=D[h].0;y+=D[h].1;
    let n=k+1; if x.abs()>1450||y.abs()>1450{let r=if n>3120&&self.w[n-3120..n-104]==self.w[n-3016..]{"highway"}else{"edge"};return Some(R{res:r,lap:m,first:hist.get(0).cloned().unwrap_or_default(),hist,end:(x,y-2*m as i32)})}
    if n%2000==0{ if n>3120&&self.w[n-3120..n-104]==self.w[n-3016..]{return Some(R{res:"highway",lap:m,first:hist.get(0).cloned().unwrap_or_default(),hist,end:(x,y-2*m as i32)})}
     if n>400000{return Some(R{res:"limit",lap:m,first:hist.get(0).cloned().unwrap_or_default(),hist,end:(x,y)})}}}
   let t=toks(&self.w,&self.v);if !matches!(t.get(0),Some(T::P(0))){return Some(R{res:"startcut",lap:m,first:hist.get(0).cloned().unwrap_or_default(),hist,end:(x,y)})}
   hist.push(pieces(&t));}
  Some(R{res:"ALIVE",lap:m_max,first:hist[0].clone(),hist,end:(0,0)})}
}
fn main(){let a:Vec<String>=env::args().collect();let f=|n:&str|->[W;2]{let s=fs::read_to_string(format!("{}/{}",a[1],n)).unwrap();let v:Vec<W>=s.split_whitespace().map(rd).collect();[v[0].clone(),v[1].clone()]};
 let j=["RRRLRLRRLLLLRRLLLLRRLRRRRLRLLLLRLRRRRLLLLRLR","RRRLRLLLLRRRRLRRLRRRRLRLLRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRRRRLLLLRLLRRRRLLRLR"];
 let mk=|w:[W;2],off,v|{let dx=[disp(&w[0]).0,disp(&w[1]).0];K{w,off,v,dx}};
 let ks=[mk(f("mover_words.txt"),[0,4],-2),mk([rd(j[0]),rd(j[1])],[0,2],0),mk(f("step_words3.txt"),[0,0],2)];
 let nm=['m','j','s'];let mut s=Sim{g:vec![0;(S*S) as usize],now:vec![2;(S*S) as usize],w:vec![],v:rd(VS)};
 let t0=Instant::now();let secs:f64=a[3].parse().unwrap();let mode=&a[2][..];
 let show=|o:&[O]|o.iter().map(|x|format!("{}{}:{}",nm[x.k],x.p,x.g)).collect::<Vec<_>>().join(" ");
 let gaps=|a:usize,b:usize|->Vec<i32>{let v=[-1,0,1];if v[b]>v[a]{(4..12).collect()}else{(0..9).collect()}};
 let mut cases:Vec<Vec<O>>=vec![];let o=|k,p,g|O{k,p,g};
 if mode=="control"{for k in 0..3{for p in 0..2{cases.push(vec![o(k,p,20)])}}}
 if mode=="match"{for(a,b)in[(0,1),(0,2),(1,2)]{for p in 0..2{for q in 0..2{for g in 16..18{cases.push(vec![o(a,p,20),o(b,q,g)])}}}}}
 if mode=="pairs"{for a in 0..3{for b in 0..3{let hi=if gaps(a,b)[0]==4{24}else{20};for g in gaps(a,b)[0]..hi{for p in 0..2{for q in 0..2{cases.push(vec![o(a,p,20),o(b,q,g)])}}}}}}
 if mode=="tri"{for a in 0..3{for b in 0..3{for c in 0..3{for &g in &gaps(a,b){for &e in &gaps(b,c){for z in 0..8{cases.push(vec![o(a,z&1,20),o(b,z>>1&1,g),o(c,z>>2,e)])}}}}}}}
 if mode=="core2"{for(mp,jp,sp,g,e)in[(0,0,0,5,5),(1,0,0,5,5),(0,1,1,5,6),(1,1,1,5,6)]{for k in 0..2{for p in 0..2{for z in 0..21{cases.push(vec![o(k,p,20),o(0,mp,z),o(1,jp,g),o(2,sp,e)])}}}}}
 if mode=="core"{for(mp,jp,sp,g,e)in[(0,0,0,5,5),(1,0,0,5,5),(0,1,1,5,6),(1,1,1,5,6),(0,0,0,8,8),(1,0,0,8,8),(0,1,1,8,9),(1,1,1,8,9)]{let core=|x:i32|vec![o(0,mp,x),o(1,jp,g),o(2,sp,e)];for k in 0..3{for p in 0..2{for z in 0..13{let mut v=vec![o(k,p,20)];v.extend(core(z));cases.push(v);let mut v=core(20);v.push(o(k,p,z));cases.push(v)}}}}}
 if mode=="quad"{let mut r=88172645463325252u64;let mut n=|m:usize|{r^=r<<13;r^=r>>7;r^=r<<17;(r>>11) as usize%m};for _ in 0..400000{let len=4+n(3);let mut v=vec![];let mut pk=9;for _ in 0..len{let k=n(3);let g=if pk>2{20}else{let q=gaps(pk,k);q[n(q.len())]};v.push(o(k,n(2),g));pk=k}cases.push(v)}}
 let mmax=if mode=="core2"{100}else if mode=="quad"{88}else if mode=="control"{80}else if mode=="match"{60}else{70};
 let mut tab:BTreeMap<(String,&'static str),usize>=BTreeMap::new();let mut done=0;
 for c in &cases{if t0.elapsed().as_secs_f64()>secs{println!("TIMEOUT after {} of {}",done,cases.len());break}done+=1;
  let ty:String=c.iter().map(|x|nm[x.k]).collect();
  let meets=(0..c.len()).any(|i|(i+1..c.len()).any(|j|c[j].k>c[i].k));let ty=if mode=="quad"{format!("len{}{}",c.len(),if meets{" meet"}else{" apart"})}else{ty};
  match s.run(&ks,c,3,mmax){None=>{*tab.entry((ty,"nofit")).or_default()+=1;if mode!="quad"{println!("{} | nofit",show(c))}}
   Some(r)=>{let mx=r.hist.iter().map(|h|h.len()).max().unwrap_or(0);let res=if r.res=="highway"{if r.end.1>0{"hw-out"}else{"hw-in"}}else{r.res};
    *tab.entry((ty.clone(),res)).or_default()+=1;
    if mx>c.len(){*tab.entry((ty.clone(),"(transient more pieces)")).or_default()+=1}
    if r.res=="ALIVE"&&meets{*tab.entry((ty.clone(),"(ALIVE though objects should meet)")).or_default()+=1}
    let last:Vec<_>=r.hist.iter().rev().take(2).collect();let grew=r.res=="ALIVE"&&r.hist.last().unwrap().len()>c.len();if grew{*tab.entry((ty,"(GREW)")).or_default()+=1}
    if mode!="quad"||mx>c.len()||(r.res=="ALIVE"&&meets)||grew||!matches!(r.res,"ALIVE"|"highway"){println!("{} | {} lap {} | first {:?} | max {} | last2 {:?}{}",show(c),res,r.lap,r.first,mx,last,if grew{" GREW"}else{""})}}}}
 println!("== {} cases run {} of {} in {:.1}s",mode,done,cases.len(),t0.elapsed().as_secs_f64());for((a,b),n)in tab{println!("{:10} {:36} {}",a,b,n)}
}
