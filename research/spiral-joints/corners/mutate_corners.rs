use std::collections::HashSet;
use std::{collections::{HashMap,BTreeMap},sync::{Mutex,atomic::{AtomicUsize,Ordering::*}},env,fs};
const S:usize=3072; const O:usize=S/2*S+S/2;
const D:[isize;4]=[S as isize,1,-(S as isize),-1];
const VS:&str="RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR";
#[derive(Clone)] struct St{g:Vec<u8>,p:usize,h:usize}
impl St{ #[inline] fn go(&mut self,n:usize,out:&mut Vec<u8>){ for _ in 0..n{ let c=self.g[self.p]; out.push(c); self.g[self.p]=c^1; self.h=if c==1{(self.h+3)&3}else{(self.h+1)&3}; self.p=(self.p as isize+D[self.h]) as usize; } } }
type Tok=(usize,Vec<u8>,usize); // number of V, the fixed word after it, start
fn tokens(w:&[u8],v:&[u8])->Vec<Tok>{ let v3=[v,v,v].concat(); let mut r=vec![]; let mut i=0;
  while i+96<=w.len(){ if w[i]==v3[0]&&w[i..i+96]==v3[..]{ let mut j=i; while j+32<=w.len()&&&w[j..j+32]==v{j+=32} r.push((i,j)); i=j }else{i+=1} }
  (0..r.len().saturating_sub(1)).map(|k|((r[k].1-r[k].0)/32,w[r[k].1..r[k+1].0].to_vec(),r[k].0)).collect() }

// each stable joint: (V increment, word, drift along the wall; None for a corner)
type J=(isize,Vec<u8>,Option<isize>);
#[derive(Clone,PartialEq,Eq,Hash,PartialOrd,Ord,Debug)] enum Res{Highway,Edge,Reg(Vec<J>),Other}
fn xy(p:u32)->(isize,isize){((p as usize%S) as isize,(p as usize/S) as isize)}
fn canon(mut x:Vec<J>)->Vec<J>{let mut b=x.clone(); for _ in 0..x.len(){x.rotate_left(1); if x<b{b=x.clone()}} b}
fn classify(w:&[u8],q:&[u32],v:&[u8])->Res{ let mut t=tokens(w,v); t.pop(); let n=t.len();
  for p in 1..=100{ if n<3*p+1{break}
    if (n-3*p..n-2*p).all(|i|t[i].1==t[i+p].1&&t[i+p].1==t[i+2*p].1&&t[i+2*p].0+t[i].0==2*t[i+p].0){
      let dir=|i:usize|{let a=xy(q[t[i].2]);let b=xy(q[t[i].2+32]);((b.0-a.0)/4,(b.1-a.1)/4)};
      let r:Vec<J>=(n-1-p..n-1).map(|i|{ let e=|i:usize|xy(q[t[i].2+32*t[i].0]); let d=dir(i); let(a,b)=(e(i),e(i-p));
        let dr=if dir(i+1)==d{Some((a.0-b.0)*d.0+(a.1-b.1)*d.1)}else{None}; (t[i].0 as isize-t[i-p].0 as isize,t[i].1.clone(),dr)}).collect();
      if r.iter().any(|x|x.0!=0){return Res::Reg(canon(r))} } } Res::Other }

type C=(isize,usize,char,Vec<u8>); // k, V count, kind (X convex, C concave, J joint), word
struct W{g:St,w:Vec<u8>,q:Vec<u32>,d:Vec<usize>}
#[derive(PartialEq,Clone,Debug)] enum E{High,Edge,Reg(Vec<J>,Vec<C>),Tr,Other}
impl W{ fn new(b:&St)->W{W{g:b.clone(),w:vec![],q:vec![],d:vec![]}}
 fn start(&mut self,b:&St,f:&[usize]){ for &x in &self.q{self.g.g[x as usize]=b.g[x as usize]} for &x in &self.d{self.g.g[x]=b.g[x]} self.d=f.to_vec(); self.g.p=b.p;self.g.h=b.h;for &c in f{self.g.g[c]^=1} self.w.clear();self.q.clear(); }
 fn run(&mut self,max:usize,v:&[u8])->E{ while self.w.len()<max{ for _ in 0..5000{self.q.push(self.g.p as u32);self.g.go(1,&mut self.w)} let n=self.w.len();let w=&self.w; if n>=5000&&w[n-3224..n-104]==w[n-3120..]{return E::High} let(x,y)=(self.g.p%S,self.g.p/S); if x<130||x>S-130||y<130||y>S-130{return E::Edge} }
  match classify(&self.w,&self.q,v){Res::Reg(j)=>{let c=self.corners(j.len(),v); if j.iter().any(|x|x.0<0){E::Tr}else{E::Reg(j,c)}},_=>E::Other} }
 fn corners(&self,p:usize,v:&[u8])->Vec<C>{ let mut t=tokens(&self.w,v);t.pop();let n=t.len(); let dir=|i:usize|{let a=xy(self.q[t[i].2]);let b=xy(self.q[t[i].2+32]);((b.0-a.0)/4,(b.1-a.1)/4)};
  let tr=|i:usize|{let(a,b)=(dir(i),dir(i+1));a.0*b.1-a.1*b.0}; let r=n-1-p..n-1; let s:isize=r.clone().map(|i|tr(i)).sum::<isize>().signum(); r.map(|i|{let c=tr(i);(t[i].0 as isize-t[i-p].0 as isize,t[i].0,if c==0{'J'}else if c==s{'X'}else{'C'},t[i].1.clone())}).collect() } }
fn sw(w:&[u8])->String{w.iter().map(|&c|if c==1{'L'}else{'R'}).collect()}
fn show(c:&[C])->String{c.iter().map(|x|format!("{}{}{}{}",x.1,if x.0>0{format!("(+{})",x.0)}else{String::new()},x.2,x.3.len())).collect::<Vec<_>>().join(" ")}
fn pt(c:usize)->(isize,isize){((c%S) as isize-(S/2-50) as isize,(c/S) as isize-(S/2+50) as isize)} // (col,-row) of the board file
fn full(z:&mut W,b:&St,f:&[usize],v:&[u8],m1:usize,m2:usize)->E{ z.start(b,f); let r=z.run(m1,v); if r==E::Tr||r==E::Other{z.run(m2,v)}else{r} }
fn combos(c:&[usize],k:usize)->Vec<Vec<usize>>{let mut r=vec![];for i in 0..c.len(){r.push(vec![c[i]]);if k>1{for j in i+1..c.len(){r.push(vec![c[i],c[j]]);if k>2{for l in j+1..c.len(){r.push(vec![c[i],c[j],c[l]])}}}}}r}
fn thin(mut x:Vec<Vec<usize>>,cap:usize)->Vec<Vec<usize>>{let mut s=88172645463325252u64;let n=x.len();for i in 0..cap.min(n){s^=s<<13;s^=s>>7;s^=s<<17;x.swap(i,i+(s as usize)%(n-i))}x.truncate(cap);x}
fn main(){ let a:Vec<String>=env::args().collect(); let f=fs::read_to_string(format!("{}.txt",a[1])).unwrap(); let cap3:usize=a[2].parse().unwrap(); let mut li=f.lines(); let h:Vec<isize>=li.next().unwrap().split_whitespace().map(|x|x.parse().unwrap()).collect();
  let at=|x:isize,y:isize|((S as isize/2+50+y)*S as isize+S as isize/2-50+x) as usize; let mut b=St{g:vec![0;S*S],p:at(h[1],-h[0]),h:h[2] as usize};
  for(r,l) in li.enumerate(){for(c,ch) in l.bytes().enumerate(){if ch==b'X'{b.g[at(c as isize,-(r as isize))]=1}}}
  let v:Vec<u8>=VS.bytes().map(|c|(c==b'L') as u8).collect(); let mut w0=vec![]; let warm=200000; b.go(warm,&mut w0);
  let mut z=W::new(&b); let base=full(&mut z,&b,&[],&v,600000,600000); let E::Reg(ref bj,ref bc)=base else{panic!("{:?}",base)}; let p=bj.len();
  println!("== {} warm={} p={} {}",a[1],warm,p,show(bc)); let bset:HashSet<Vec<u8>>=bc.iter().map(|x|x.3.clone()).collect();
  let tk=tokens(&z.w,&v); let tq=z.q.clone(); let uniq=|a:usize,b:usize|{let mut c:Vec<usize>=tq[a..b].iter().map(|&x|x as usize).collect();c.sort();c.dedup();c};
  // corner classes: (kind from length, word, constant wall before?, after?)
  let mut cls:Vec<(usize,bool,bool)>=vec![]; let mut found:BTreeMap<(char,Vec<u8>),(usize,Vec<usize>,String,usize)>=BTreeMap::new(); let mut spir:BTreeMap<String,usize>=BTreeMap::new();
  for r in 1..=p{ let len=tk[r].1.len(); let(cb,ca)=(tk[r+p].0==tk[r].0,tk[r+1+p].0==tk[r+1].0); if len!=49&&!cb&&!ca{continue} if cls.contains(&(len,cb,ca)){continue} cls.push((len,cb,ca));
    let e=tk[r].2+32*tk[r].0; let c1=uniq(e.saturating_sub(48),e+len+48); let e2=tk[r+p].2+32*tk[r+p].0; let mut cells=c1.clone(); cells.extend(uniq(e2.saturating_sub(48),e2+len+48)); cells.sort();cells.dedup();
    let mut js=combos(&cells,2); if len==49{js.extend(combos(&c1,3).into_iter().filter(|x|x.len()==3))} let n2=js.len(); let mut s=88172645463325252u64^(r as u64*7919); let mut rn=||{s^=s<<13;s^=s>>7;s^=s<<17;s as usize}; let k=cap3;
    let mut h3=HashSet::new(); while h3.len()<k{let mut t=vec![cells[rn()%cells.len()],cells[rn()%cells.len()],cells[rn()%cells.len()]];t.sort();t.dedup();if t.len()==3{h3.insert(t);}} let mut h3:Vec<_>=h3.into_iter().collect();h3.sort(); js.extend(h3);
    let nx=AtomicUsize::new(0); let cnt=Mutex::new([0usize;7]); let fm=Mutex::new((&mut found,&mut spir));
    std::thread::scope(|sc|for _ in 0..2{sc.spawn(||{let mut z=W::new(&b); loop{let i=nx.fetch_add(1,Relaxed);if i>=js.len(){break} let r=full(&mut z,&b,&js[i],&v,600000,2500000);
      let ix=match &r{E::High=>0,E::Edge=>1,E::Reg(j,_) if j==bj=>2,E::Reg(..)=>3,E::Tr=>4,E::Other=>5}; cnt.lock().unwrap()[ix]+=1;
      if ix==3{ if let E::Reg(_,c)=&r{ let mut g=fm.lock().unwrap(); *g.1.entry(show(c)).or_default()+=1; for x in c{ if x.2!='J'&&!bset.contains(&x.3){let e=g.0.entry((x.2,x.3.clone())).or_insert((0,js[i].clone(),show(c),c.len()));e.0+=1} } } }
      if ix==4||ix==5{println!("   UNRESOLVED {:?} {:?}",ix,js[i].iter().map(|&c|pt(c)).collect::<Vec<_>>())} }});});
    let c=cnt.into_inner().unwrap(); println!("[corner len={} (1-lap cells {}) V before={} after={} const {}/{}] cells={} trials={} ({} exhaustive, {} sampled 3): highway={} edge={} base={} NEW={} transient={} other={}",len,c1.len(),tk[r].0,tk[r+1].0,cb,ca,cells.len(),js.len(),n2,js.len()-n2,c[0],c[1],c[2],c[3],c[4],c[5]); }
  println!("new spirals (kinds={}):",spir.len()); for (k,n) in &spir{println!("  {}x {}",n,k)}
  println!("new corner words:"); for((k,w),(n,q,s,pp)) in &found{println!("  {} len={} n={} p={} flips={:?} spiral=[{}] word={}",k,w.len(),n,pp,q.iter().map(|&c|pt(c)).collect::<Vec<_>>(),s,sw(w))}
  // plant scars next to every new concave corner
  for((k,cw),(_,q,_,_)) in &found{ if *k!='C'{continue} let mut s=b.clone(); for &c in q{s.g[c]^=1} let mut u=vec![]; s.go(400000,&mut u); eat(&s,&v,cw,&a[1]); }
  if a.len()>3||true{ let cw=bc.iter().find(|x|x.2=='C').unwrap().3.clone(); eat(&b,&v,&cw,&a[1]) }
}
fn eat(s:&St,v:&[u8],cw:&Vec<u8>,name:&str){ let mut z=W::new(s); z.start(s,&[]); let sb=z.run(600000,v); let E::Reg(ref sj,ref sc)=sb else{println!("eat: not regular {:?}",matches!(sb,E::Tr));return}; let p=sj.len(); let tk=tokens(&z.w,v); let tq=z.q.clone(); let known:HashSet<Vec<u8>>=sc.iter().map(|x|x.3.clone()).collect();
  println!("EAT {} concave len {} in {}",name,cw.len(),show(sc));
  for r in 1..=2*p{ for side in 0..2{ let t=if side==0{&tk[r]}else{&tk[r+1]}; if tk[r].1!=*cw{continue} let n=t.0; if n<10{if r<=p{println!("  side {} wall V={} too short",side,n)} continue} if r>p{continue}
    let c0=t.2+32*(n/2); let mut c:Vec<usize>=tq[c0-32..c0+64].iter().map(|&x|x as usize).collect();c.sort();c.dedup(); let js:Vec<_>=thin(combos(&c,3).into_iter().filter(|x|x.len()==3).collect(),100000);
    let nx=AtomicUsize::new(0); let tr=AtomicUsize::new(0); let ws=Mutex::new(vec![]); std::thread::scope(|sc|for _ in 0..2{sc.spawn(||{let mut z=W::new(s);loop{ if ws.lock().unwrap().len()>=5{break} let i=nx.fetch_add(1,Relaxed);if i>=js.len(){break} tr.fetch_add(1,Relaxed); z.start(s,&js[i]); let e=z.run(130000,v); if e==E::High||e==E::Edge{continue}
      let l:Vec<_>=tokens(&z.w,v).into_iter().filter(|x|x.2>70000&&!known.contains(&x.1)).map(|x|x.1.len()).collect(); if l.len()>=2&&l.iter().all(|&x|x<1000){ws.lock().unwrap().push((l,js[i].clone()))} }});});
    let ws=ws.into_inner().unwrap(); println!("  side {} V={} writer trials={} writers={}",if side==0{"in"}else{"out"},n,tr.load(Relaxed),ws.len());
    let dv=tq[c0+32] as isize-tq[c0] as isize; for (l,q) in &ws{ for d in [-2isize,0,1]{ let f:Vec<usize>=q.iter().map(|&x|(x as isize+dv*d) as usize).collect(); let r=full(&mut z,s,&f,v,2000000,4000000); let o=match &r{E::High=>"HIGHWAY".to_string(),E::Reg(j,_) if j==sj=>"ABSORBED".into(),E::Reg(_,c)=>format!("CHANGED {}",show(c)),x=>format!("{:?}",x).chars().take(40).collect()};
      println!("    scar {:?} shift {}V flips {:?}: {} after {}k",&l[..2],d,f.iter().map(|&c|pt(c)).collect::<Vec<_>>(),o,z.w.len()/1000) } } } } }
