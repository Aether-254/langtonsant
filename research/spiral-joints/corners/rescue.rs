use std::{collections::{HashMap,HashSet,BTreeMap},sync::{Mutex,atomic::{AtomicUsize,Ordering::*}},env,fs};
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
struct W{g:St,w:Vec<u8>,q:Vec<u32>}
impl W{fn trial(&mut self,b:&St,f:&[usize],v:&[u8],max:usize)->Res{ self.g.g.copy_from_slice(&b.g);self.g.p=b.p;self.g.h=b.h;for &c in f{self.g.g[c]^=1} self.w.clear();self.q.clear();
  while self.w.len()<max{ for _ in 0..10000{self.q.push(self.g.p as u32);self.g.go(1,&mut self.w)} let n=self.w.len(); let w=&self.w; if n>=5200&&w[n-5200..n-104]==w[n-5096..]{return Res::Highway}
   let(x,y)=(self.g.p%S,self.g.p/S); if x<240||x>S-240||y<240||y>S-240{return if n>=1500&&w[n-1500..n-104]==w[n-1396..]{Res::Highway}else{Res::Edge}} } classify(&self.w,&self.q,v)}}
fn batch(name:&str,b:&St,js:&[Vec<usize>],v:&[u8],max:usize,base:&Res)->BTreeMap<Res,(usize,Vec<usize>)>{
  let nx=AtomicUsize::new(0); let m=Mutex::new(BTreeMap::<Res,(usize,Vec<usize>)>::new());
  std::thread::scope(|sc|for _ in 0..6{sc.spawn(||{let mut w=W{g:b.clone(),w:vec![],q:vec![]}; loop{let i=nx.fetch_add(1,Relaxed); if i>=js.len(){break} let mut r=w.trial(b,&js[i],v,max); if r==Res::Other{r=w.trial(b,&js[i],v,4000000)} m.lock().unwrap().entry(r).or_insert((0,js[i].clone())).0+=1; }});});
  let m=m.into_inner().unwrap(); let c=|f:&dyn Fn(&Res)->bool|m.iter().filter(|x|f(x.0)).map(|x|x.1.0).sum::<usize>();
  let bw:Vec<Vec<u8>>=if let Res::Reg(r)=base{r.iter().filter(|x|x.2.is_some()).map(|x|x.1.clone()).collect()}else{vec![]};
  let mut lens=BTreeMap::<(usize,isize),usize>::new(); let mut mv=vec![];
  for(r,(n,ex)) in &m{ if let Res::Reg(j)=r{ for x in j{ if let Some(d)=x.2{ if !bw.contains(&x.1){*lens.entry((x.1.len(),d)).or_default()+=n} } } if j.iter().any(|x|x.0<0||x.2.map_or(false,|d|d!=0)){mv.push((n,ex,j))} } }
  println!("[{}] trials={} highway={} same={} new={} ({} kinds) other={} edge={} MOVING={}",name,js.len(),c(&|r|*r==Res::Highway),c(&|r|r==base),c(&|r|matches!(r,Res::Reg(_))&&r!=base),m.keys().filter(|r|matches!(r,Res::Reg(_))&&*r!=base).count(),c(&|r|*r==Res::Other),c(&|r|*r==Res::Edge),mv.iter().map(|x|*x.0).sum::<usize>());
  println!("   new scars (len,drift):count {:?}",lens);
  for x in mv.iter().take(8){println!("   MOVER n={} flips={:?} {:?}",x.0,x.1,x.2.iter().map(|y|(y.0,y.1.len(),y.2)).collect::<Vec<_>>())}
  if let Some(x)=m.get(&Res::Other){println!("   OTHER ex {:?}",x.1)} m }
fn combos(c:&[usize],k:usize)->Vec<Vec<usize>>{let mut r=vec![];for i in 0..c.len(){r.push(vec![c[i]]);if k>1{for j in i+1..c.len(){r.push(vec![c[i],c[j]]);if k>2{for l in j+1..c.len(){r.push(vec![c[i],c[j],c[l]])}}}}}r}
fn thin(mut x:Vec<Vec<usize>>,cap:usize)->Vec<Vec<usize>>{let mut s=88172645463325252u64;let n=x.len();for i in 0..cap.min(n){s^=s<<13;s^=s>>7;s^=s<<17;x.swap(i,i+(s as usize)%(n-i))}x.truncate(cap);x}

// log of non-base words: (lap number since start, side index in lap, V before, length, V after)
fn log(w:&[u8],v:&[u8],bw:&HashMap<Vec<u8>,usize>)->Vec<(usize,usize,usize)>{ tokens(w,v).iter().filter(|t|!bw.contains_key(&t.1)).map(|t|(t.2,t.0,t.1.len())).collect() }
fn main(){ let a:Vec<String>=env::args().collect(); let f=fs::read_to_string(format!("{}.txt",a[1])).unwrap(); let max:usize=a[2].parse().unwrap(); let mut li=f.lines(); let h:Vec<isize>=li.next().unwrap().split_whitespace().map(|x|x.parse().unwrap()).collect();
  let at=|x:isize,y:isize|((S as isize/2-150+y+200)*S as isize+S as isize/2-50+x) as usize; let mut b=St{g:vec![0;S*S],p:at(h[1],-h[0]),h:h[2] as usize};
  for(r,l) in li.enumerate(){for(c,ch) in l.bytes().enumerate(){if ch==b'X'{b.g[at(c as isize,-(r as isize))]=1}}}
  let v:Vec<u8>=VS.bytes().map(|c|(c==b'L') as u8).collect(); let mut w=vec![]; b.go(200000,&mut w);
  let mut z=W{g:b.clone(),w:vec![],q:vec![]}; let base=z.trial(&b,&[],&v,1500000); let Res::Reg(ref bj)=base else{panic!("{:?}",base)}; let p=bj.len();
  println!("== {} p={} {:?}",a[1],p,bj.iter().map(|x|(x.0,x.1.len())).collect::<Vec<_>>());
  let bw:HashMap<Vec<u8>,usize>=bj.iter().map(|x|(x.1.clone(),x.1.len())).collect(); let tk=tokens(&z.w,&v); let tq=z.q.clone();
  let uniq=|a:usize,b:usize|{let mut c:Vec<usize>=tq[a..b].iter().map(|&x|x as usize).collect();c.sort();c.dedup();c};
  let wr:usize=a[3].parse().unwrap(); let n3:usize=a[4].parse().unwrap(); let n=tk[wr].0; let c0=tk[wr].2+32*(n/2); let dv=tq[c0+32] as isize-tq[c0] as isize;
  // writers (first of each kind)
  let js:Vec<_>=combos(&uniq(c0-32,c0+64),3).into_iter().filter(|x|x.len()==3).collect(); let nx=AtomicUsize::new(0); let ws=Mutex::new(vec![]);
  std::thread::scope(|sc|for _ in 0..2{sc.spawn(||{let mut w=W{g:b.clone(),w:vec![],q:vec![]};loop{let i=nx.fetch_add(1,Relaxed);if i>=js.len(){break} let r=w.trial(&b,&js[i],&v,250000);if r==Res::Highway||r==base{continue}
    let k:Vec<usize>=log(&w.w,&v,&bw).iter().filter(|x|x.0>100000).map(|x|x.2).collect(); if k.len()>4&&k.iter().all(|&x|x<400){ws.lock().unwrap().push((js[i].clone(),k[..4].to_vec()))}}});});
  let mut ws=ws.into_inner().unwrap(); ws.sort(); println!("wall {} V={} writers {}",wr,n,ws.len());
  let at2=|c:usize|((c%S) as isize-(S as isize/2-50),(c/S) as isize-(S as isize/2-150+200)); // (col, -row) of the board file
  let nm=|w:&[u8]|w.iter().map(|&c|if c==1{'L'}else{'R'}).collect::<String>();
  let mut sigs:HashSet<Vec<usize>>=HashSet::new(); let mut used=0;
  for (q,_) in &ws{ let f:Vec<usize>=q.iter().map(|&c|(c as isize+dv*5) as usize).collect(); z.trial(&b,&f,&v,900000); let tk=tokens(&z.w,&v); let odd:Vec<&Tok>=tk.iter().filter(|t|!bw.contains_key(&t.1)).collect();
    let Some(fi)=odd.iter().position(|t|t.1.len()>1500)else{println!("writer {:?}: no fatal word",f);continue}; if fi<7{continue}
    let sig:Vec<usize>=odd[fi-6..fi].iter().map(|t|t.1.len()).collect(); if !sigs.insert(sig.clone()){continue} used+=1; if used>2{break}
    println!("SCAR flips {:?} at warm 200000: lens before fatal {:?}, fatal len {} at step {}",f.iter().map(|&c|at2(c)).collect::<Vec<_>>(),sig,odd[fi].1.len(),odd[fi].2+32*odd[fi].0);
    for d in (0..5).rev(){let t=odd[fi-d];println!("   lap F-{} step {} V {} word {}",d,t.2+32*t.0,t.0,nm(&t.1[..t.1.len().min(260)]))}
    for back in 2..=4{let(x,y)=(&odd[fi].1,&odd[fi-back].1);println!("   fatal vs F-{} common prefix {} of {}",back,x.iter().zip(y).take_while(|(a,b)|a==b).count(),y.len())}
    let wq=z.q.clone(); let mut s=b.clone(); for &c in &f{s.g[c]^=1} let mut done=0;
    let mut stages:Vec<(String,usize,usize,usize)>=(0..6).rev().map(|d|{let t=odd[fi-d];let e=t.2+32*t.0;(format!("F-{}",d),e-96,e-96,e+t.1.len().min(300)+32)}).collect(); let e=odd[fi].2+32*odd[fi].0; stages.push(("F+500".into(),e+500,e+500,e+900));
    for (name,t0,a0,a1) in stages{ let mut u=vec![]; s.go(t0-done,&mut u); done=t0; let mut c:Vec<usize>=wq[a0..a1].iter().map(|&x|x as usize).collect();c.sort();c.dedup();
      let mut js=combos(&c,2); let n12=js.len(); let mut r=0x9E3779B97F4A7C15u64^(t0 as u64); for _ in 0..n3{let mut k=vec![];while k.len()<3{r^=r<<13;r^=r>>7;r^=r<<17;let x=c[(r%c.len() as u64)as usize];if !k.contains(&x){k.push(x)}}js.push(k)}
      let nx=AtomicUsize::new(0); let m=Mutex::new((BTreeMap::<Res,(usize,Vec<usize>)>::new(),BTreeMap::<Vec<(usize,usize)>,usize>::new(),[0usize;4]));
      std::thread::scope(|sc|for _ in 0..2{sc.spawn(||{let mut w=W{g:s.clone(),w:vec![],q:vec![]};loop{let i=nx.fetch_add(1,Relaxed);if i>=js.len(){break} let mut r=w.trial(&s,&js[i],&v,900000); if r==Res::Other{r=w.trial(&s,&js[i],&v,3500000)}
        let mut g=m.lock().unwrap(); if r!=Res::Highway{ g.2[js[i].len()]+=1; let mut o:Vec<(usize,usize)>=log(&w.w,&v,&bw).iter().map(|x|(x.1,x.2)).collect();o.truncate(10);*g.1.entry(o).or_default()+=1; }
        let en=g.0.entry(r).or_insert((0,js[i].clone())); en.0+=1; if js[i].len()<en.1.len(){en.1=js[i].clone()} }});});
      let (m,tr,ns)=m.into_inner().unwrap(); println!(" STAGE {} warm_after_scar={} cells={} trials={} (1-2 flips exhaustive {}, 3 flips {}) highway={} survivors by flips {:?}",name,t0,c.len(),js.len(),n12,n3,m.get(&Res::Highway).map_or(0,|x|x.0),&ns[1..]);
      for (k,(c,ex)) in &m{ if *k==Res::Highway{continue} let ds=match k{Res::Reg(_) if *k==base=>"BASE (scar gone)".into(),Res::Reg(j)=>format!("NEW {:?}",j.iter().map(|x|(x.0,x.1.len(),x.2)).collect::<Vec<_>>()),x=>format!("{:?}",x)}; println!("    {} x{} example {:?}",ds,c,ex.iter().map(|&c|at2(c)).collect::<Vec<_>>()) }
      let mut tr:Vec<_>=tr.into_iter().collect(); tr.sort_by_key(|x|std::cmp::Reverse(x.1)); for (o,c) in tr.iter().take(6){println!("      odd words after (V before,len) x{}: {:?}",c,o)} } }
}
