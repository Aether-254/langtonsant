// What do disturbances do inside a long corner? A long corner contains a chain of copies of the 30-turn piece Q.
// Changes every set of up to DEPTH squares near the middle of the chain and prints, lap by lap, how the turning word splits into Q runs and other pieces.
// Lost runs are printed from 14 laps on, one for each kind.
// Usage: chain CORNERS NAME DEPTH LAPS THREADS GROW SECONDS.  The model is the one of repair.rs.
use std::{collections::{HashMap,BTreeMap},env,fs,sync::{Mutex,atomic::{AtomicU64,Ordering::*}},time::Instant};
const VS:&str="RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"; const S:i32=2400; const O:i32=S/2; const DX:[i32;4]=[0,1,0,-1]; const DY:[i32;4]=[1,0,-1,0];
const NEAR:i32=250; /* first visits this close to the corner count */ const KP:i32=20; const M0:i32=20;
fn b(s:&str)->Vec<u8>{s.bytes().map(|c|(c==b'L') as u8).collect()}
fn st(w:&[u8])->String{w.iter().map(|c|if *c==1{'L'}else{'R'}).collect()}
fn at(x:i32,y:i32)->usize{((y+O)*S+x+O) as usize}
struct Rng(u64); impl Rng{fn u(&mut self)->u64{self.0^=self.0<<13;self.0^=self.0>>7;self.0^=self.0<<17;self.0.wrapping_mul(0x2545F4914F6CDD1D)>>16} fn b(&mut self,k:usize)->usize{(self.u()%k as u64) as usize}}
#[derive(Clone)] struct Corner{name:String,vex:bool,w:Vec<Vec<u8>>,off:Vec<i32>} // off: how many squares before the common mark the word starts
#[derive(Clone,PartialEq,Debug)] struct Pc{h:u64,len:u32,net:i32,at:u32,x:i32,y:i32,ex:i32,ey:i32} // start and end square
struct W{g:Vec<u8>,seen:Vec<u32>,ep:u32,log:Vec<(u32,u8)>,w:Vec<u8>,p:Vec<(i16,i16)>,laps:i32,xs:i32,ys:i32,vex:bool,v:Vec<u8>,f:Vec<usize>} // f: changed squares
struct Res{dead:bool,time:u64,fresh:Vec<(i32,i32,u64,i32)>,pc:Vec<Vec<Pc>>,words:Vec<Vec<u8>>} // fresh: square, time, lap
impl W{
 fn new(v:&[u8])->W{let n=(S*S) as usize;W{g:vec![0;n],seen:vec![0;n],ep:0,log:vec![],w:vec![],p:vec![],laps:0,xs:0,ys:0,vex:false,v:v.to_vec(),f:vec![]}}
 // corner mark of lap m
 fn mark(&self,m:i32)->(i32,i32){if self.vex{(-2*m,2*m)}else{(2*m,2*m)}}
 fn start(&self,m:i32)->(i32,i32){(self.xs-6*m,2*m)}
 fn stop(&self,m:i32)->i32{self.ys-6*m}
 fn past(&self,y:i32,m:i32)->bool{if self.vex{y<= -self.stop(m)}else{y>=self.stop(m)}}
 // paint the walls from the words of the first laps, then run M0 laps
 fn base(&mut self,c:&Corner,laps:i32)->bool{ self.vex=c.vex; self.laps=laps; self.xs=((8*laps+100)/4)*4; self.ys=8*laps+100;
  for v in self.g.iter_mut(){*v=0} let mut ini:HashMap<usize,(u8,u8)>=HashMap::new(); let mut log=vec![];
  for m in 0..KP{ let k=(m as usize)%c.w.len(); let(mut x,mut y)=self.start(m); let a=self.mark(m).0+c.off[k]; if (x-a)&3!=0{return false}
   let mut w=vec![]; for _ in 0..(x-a)/4{w.extend(&self.v)} w.extend(&c.w[k]); let mut h=0usize; let mut q=0; loop{ let z=if q<w.len(){w[q]}else{self.v[(q-w.len())%32]}; if q>=w.len()&&(q-w.len())%32==0&&((if self.vex{-y}else{y})>=self.ys+100-10*m||q>60000){break}
    let i=at(x,y); match ini.get(&i){None=>{ if m>=15&&q>=64&&z==1{return false} ini.insert(i,(z,z^1));log.push(i)} Some(&(f,n))=>{if n!=z{return false} ini.insert(i,(f,z^1));}} h=(h+if z==1{3}else{1})&3;x+=DX[h];y+=DY[h];q+=1;
    if x.abs()>O-20||y.abs()>O-20{return false} } if q>60000{return false} }
  for i in log{self.g[i]=ini[&i].0} for z in self.seen.iter_mut(){*z=0} self.ep=1; self.log.clear();
  let mut r=Res{dead:false,time:0,fresh:vec![],pc:vec![],words:vec![]}; for m in 0..M0{ if !self.lap(m,&mut r,0){return false} } 
  if r.pc[1..].iter().any(|p|p.iter().filter(|z|z.net!=0).count()!=1){return false}
  for m in 0..M0{ if r.pc[m as usize].len()!=r.pc[(m as usize)%c.w.len()+0].len()&&m>2{return false} }
  self.log.clear(); self.ep=2; true }
 fn undo(&mut self){while let Some((i,v))=self.log.pop(){self.g[i as usize]=v}}
 // one lap; false: lost
 fn lap(&mut self,m:i32,r:&mut Res,words:usize)->bool{ let(mut x,mut y)=self.start(m); let mut h=0usize; self.w.clear();self.p.clear(); let(cx,cy)=self.mark(m); let mut n=0usize; let mut done=false;
  while !done{ let i=at(x,y); let c0=self.g[i]; let c=if n<96{self.v[n&31]}else{c0}; if self.seen[i]<self.ep{ self.seen[i]=self.ep; if n>=96&&(x-cx).abs()<NEAR&&(y-cy).abs()<NEAR||self.f.contains(&i){r.fresh.push((x,y,r.time+n as u64,m))} }
   self.log.push((i as u32,c)); self.g[i]=c^1; self.w.push(c); self.p.push((x as i16,y as i16)); h=(h+if c==1{3}else{1})&3;x+=DX[h];y+=DY[h]; n+=1;
   if n&31==0||self.past(y,m){ if self.past(y,m)&&n>=96{ // the lap ends if the ant is on the clean second wall
      let w=&self.w; let e=n; if (0..32).any(|s|(0..64).all(|q|w[e-64+q]==self.v[(q+s)&31])){done=true} else if n&511==0&&n>30000{r.time+=n as u64;r.dead=true;return false} }
    if n%512==0{ let w=&self.w; if n>1500&&w[n-1144..n-104]==w[n-1040..]{r.time+=n as u64;r.dead=true;return false} if n>60000{r.time+=n as u64;r.dead=true;return false} } }
   if x.abs()>O-8||y.abs()>O-8{r.time+=n as u64;r.dead=true;return false} }
  r.time+=n as u64; let ps=self.pieces(); if ps.is_empty(){r.dead=true;return false} if words>0{for p in &ps{ if p.net!=0{r.words.push(self.w[p.at as usize..(p.at+p.len) as usize].to_vec())}}} r.pc.push(ps); true }
 // pieces between runs of at least three V
 fn pieces(&self)->Vec<Pc>{ let w=&self.w; let v=&self.v[..]; let is=|i:usize|i+32<=w.len()&&&w[i..i+32]==v; let mut r=vec![]; let(mut i,mut last)=(0,0);
  while i+96<=w.len(){ if is(i)&&is(i+32)&&is(i+64){ if i>last{ let q=&w[last..i]; let mut h=0xcbf29ce484222325u64; let mut net=0i32; for &z in q{h=(h^(z as u64+1)).wrapping_mul(0x100000001b3); net+=if z==1{-1}else{1}}
     let k=(net-(q.len() as i32/32)*0).rem_euclid(4); let net=if k==0{0}else{1}; let a=self.p[last]; let e=self.p[i]; r.push(Pc{h,len:q.len() as u32,net,at:last as u32,x:a.0 as i32,y:a.1 as i32,ex:e.0 as i32,ey:e.1 as i32}) } while is(i){i+=32} last=i }else{i+=1} } r }
 fn trial(&mut self,f:&[(i32,i32)],words:bool)->Res{ self.ep+=1; self.f=f.iter().map(|z|at(z.0,z.1)).collect(); for &(x,y) in f{let i=at(x,y);self.log.push((i as u32,self.g[i]));self.g[i]^=1}
  let mut r=Res{dead:false,time:0,fresh:vec![],pc:vec![],words:vec![]}; for m in M0..self.laps{ if !self.lap(m,&mut r,words as usize){break} } self.undo(); r }
}
// corner key per lap (word of the turning piece, counted in the frame of its mark), pieces before and after it
fn shape(w:&W,r:&Res)->Vec<(u64,usize,usize)>{ r.pc.iter().enumerate().map(|(k,p)|{ let q=p.iter().position(|z|z.net!=0); match q{Some(q)=>{let(cx,cy)=w.mark(M0+k as i32); let z=&p[q]; (z.h^((z.ex-cx) as u64).wrapping_mul(0x9E3779B97F4A7C15)^((z.ey-cy) as u64).wrapping_mul(0xD1B54A32D192ED03),q,p.len()-q-1)},None=>(0,99,99)} }).collect() }
fn period(s:&[(u64,usize,usize)],need:usize)->Option<usize>{ let n=s.len(); (1..=24).find(|&p|n>=2*p+need&&(n-p-need..n).all(|i|s[i].0==s[i-p].0)) }
// The turning word cut into runs of Q and what lies between them. A run counts from two Q on.
const QS:&str="LRRLRRRRLLLLRLRRRRLRRRRLLLLRLR";
#[derive(Clone,PartialEq)] enum T{Q(usize),D(Vec<u8>)}
fn cut(w:&[u8],q:&[u8])->Vec<T>{ let mut r=vec![]; let(mut i,mut last)=(0,0); let is=|i:usize|i+30<=w.len()&&&w[i..i+30]==q;
 while i<w.len(){ if is(i)&&is(i+30){ if i>last{r.push(T::D(w[last..i].to_vec()))} let mut n=0; while is(i){i+=30;n+=1} r.push(T::Q(n)); last=i }else{i+=1} } if last<w.len(){r.push(T::D(w[last..].to_vec()))} r }
fn hash(z:&[u8])->u64{z.iter().fold(0xcbf29ce484222325u64,|h,&c|(h^(c as u64+1)).wrapping_mul(0x100000001b3))}
fn main(){ let a:Vec<String>=env::args().collect(); let name=&a[2]; let depth:usize=a[3].parse().unwrap(); let laps:i32=a[4].parse().unwrap(); let th:usize=a[5].parse().unwrap(); let grow:i32=a[6].parse().unwrap(); let secs:u64=a[7].parse().unwrap();
 let v=b(VS); let q=b(QS); let line=fs::read_to_string(&a[1]).unwrap().lines().find(|l|l.split(' ').next()==Some(name)).unwrap().to_string(); let z:Vec<&str>=line.split(' ').collect(); let ws:Vec<Vec<u8>>=z[2..].iter().map(|z|b(z)).collect(); let k=ws.len();
 let mut w=W::new(&v); let mut c=None; for t in 0..(if k==1{1}else{7}){ let off=(0..k).map(|i|if i==0{(3-t as i32).max(0)*4}else{(t as i32-3).max(0)*4}).collect(); let d=Corner{name:name.clone(),vex:z[1]=="convex",w:ws.clone(),off}; if w.base(&d,M0+laps){c=Some(d);break} } let c=c.expect("start does not fit");
 // clean run: the ends of the turning word, and the path of the first lap
 let clean=w.trial(&[],true); assert!(!clean.dead); let ends:Vec<Vec<T>>=clean.words.iter().map(|x|cut(x,&q)).collect(); for e in &ends[..k]{println!("CLEAN {}",e.iter().map(|t|match t{T::Q(n)=>format!("Q{}",n),T::D(x)=>format!("[{}]",x.len())}).collect::<Vec<_>>().join(" "))}
 w.trial(&[],false); let mut r=Res{dead:false,time:0,fresh:vec![],pc:vec![],words:vec![]}; w.ep+=1; assert!(w.lap(M0,&mut r,0)); let pc=r.pc[0].iter().find(|p|p.net!=0).unwrap(); let word=w.w[pc.at as usize..(pc.at+pc.len) as usize].to_vec(); let cs=cut(&word,&q); let mut at0=pc.at as usize; let mut best=(0,0); for t in &cs{match t{T::Q(n)=>{if *n>best.1{best=(at0,*n)} at0+=30*n},T::D(x)=>at0+=x.len()}} let mid=best.0+30*(best.1/2); let path=w.p.clone(); w.undo();
 let step=(path[mid+30].0-path[mid].0,path[mid+30].1-path[mid].1); println!("CHAIN {} copies of Q, one copy moves by {:?}",best.1,step);
 // squares within GROW of one copy in the middle (first change), and within GROW of five copies around it (other changes)
 let near=|lo:usize,hi:usize|->Vec<(i32,i32)>{let mut s=std::collections::BTreeSet::new(); for p in &path[lo..hi]{for dx in -grow..=grow{for dy in -grow..=grow{if dx.abs()+dy.abs()<=grow{s.insert((p.0 as i32+dx,p.1 as i32+dy));}}}} s.into_iter().collect()};
 let one=near(mid,mid+30); let five=near(mid-60,mid+90); let mut jobs:Vec<Vec<(i32,i32)>>=vec![]; for &x in &one{ jobs.push(vec![x]); if depth>1{for i in 0..five.len(){ if five[i]==x{continue} jobs.push(vec![x,five[i]]); if depth>2{for j in i+1..five.len(){if five[j]!=x{jobs.push(vec![x,five[i],five[j]])}}} }} }
 println!("SQUARES {} {} JOBS {}",one.len(),five.len(),jobs.len());
 let next=AtomicU64::new(0); let seen=Mutex::new(HashMap::<u64,()>::new()); let stats:Mutex<BTreeMap<String,u64>>=Mutex::new(BTreeMap::new()); let t0=Instant::now(); let cw:Vec<u64>=clean.words.iter().map(|x|hash(x)).collect();
 // jobs in a scattered order, so that a run cut short is a sample
 let n=jobs.len() as u64; let mul=(1..).map(|i|1000003+2*i).find(|m|{let(mut a,mut b)=(*m,n);while b>0{let t=a%b;a=b;b=t}a==1}).unwrap();
 std::thread::scope(|sc|for _ in 0..th{ let(next,seen,stats,jobs,c,v,q,cw)=(&next,&seen,&stats,&jobs,&c,&v,&q,&cw); sc.spawn(move||{ let mut w=W::new(v); assert!(w.base(c,M0+laps)); let mut loc:BTreeMap<String,u64>=BTreeMap::new();
  loop{ let i=next.fetch_add(1,Relaxed); if i>=n||t0.elapsed().as_secs()>=secs{break} let f=&jobs[((i as u128*mul as u128)%n as u128) as usize]; let r=w.trial(f,true); let l=r.pc.len(); *loc.entry("runs".into()).or_default()+=1;
   if r.dead{*loc.entry(format!("lost after {:02}0s laps",l/10)).or_default()+=1; if l<6{continue}}
   if r.words.len()!=l{*loc.entry("no single turning piece".into()).or_default()+=1;continue}
   if !r.dead&&hash(&r.words[l-1])==cw[l-1]&&r.pc[l-1].len()==1{*loc.entry(if f.iter().any(|q|r.fresh.iter().any(|z|(z.0,z.1)==*q)){"changed squares met, corner as before in the end"}else{"changed squares never met"}.into()).or_default()+=1;continue}
   if r.dead&&l<14{continue}
   let per=(1..=12).find(|&p|l>3*p&&(l-2*p..l).all(|i|r.words[i]==r.words[i-p])); if !r.dead{*loc.entry(format!("alive, {}",per.map_or("not periodic".into(),|p|format!("period {}",p)))).or_default()+=1}
   let cuts:Vec<Vec<T>>=r.words.iter().map(|x|cut(x,q)).collect(); let key=hash(&cuts[3.min(l-1)..l.min(9)].iter().flat_map(|c|c.iter().flat_map(|t|match t{T::Q(_)=>vec![9u8],T::D(x)=>x.clone()})).collect::<Vec<u8>>()); if seen.lock().unwrap().insert(key,()).is_some(){continue}
   println!("{} {} laps {} {:?} :: {}",if r.dead{"LOST"}else if per.is_none(){"ODD"}else{"ALIVE"},per.unwrap_or(0),l,f,cuts.iter().zip(&r.pc).map(|(c,p)|format!("{}{}",c.iter().map(|t|match t{T::Q(n)=>format!("Q{}",n),T::D(x)=>format!("[{}:{:04x}]",x.len(),hash(x)&0xffff)}).collect::<Vec<_>>().join(""),if p.len()>1{format!("+{}",p.len()-1)}else{"".into()})).collect::<Vec<_>>().join(" ")); }
  let mut g=stats.lock().unwrap(); for(k,v) in loc{*g.entry(k).or_default()+=v} }); });
 println!("SUMMARY seconds {} done {} of {} {:?}",t0.elapsed().as_secs(),next.load(Relaxed).min(n),n,stats.lock().unwrap()); }
