use std::{env, fs, process::Command};
const N: usize = 64;
const M: usize = 512;
const TOL: f64 = 2e-12;

fn close(a: f64, b: f64) -> f64 {
    assert!(a.is_finite() && b.is_finite());
    let e = (a - b).abs() / b.abs().max(1.0);
    assert!(e <= TOL, "mismatch: {a:.17e} vs {b:.17e}, error {e:.3e}");
    e
}
fn convolution(a: &[f64], b: &[f64]) -> Vec<f64> {
    assert_eq!(a.len(), b.len());
    let mut c = vec![0.0; a.len()];
    for d in 1..a.len() {
        for m in 1..=((a.len()-1)/d) { c[d*m] += a[d]*b[m]; }
    }
    c
}
fn log_coeff(a: &[f64]) -> Vec<f64> {
    let mut c=vec![0.0; a.len()];
    for n in 1..a.len() {
        c[n]=a[n]-(1..n).map(|k| k as f64*c[k]*a[n-k]).sum::<f64>()/n as f64;
    }
    c
}
fn exp_coeff(b: &[f64]) -> Vec<f64> {
    let mut a=vec![0.0; b.len()]; a[0]=1.0;
    for n in 1..b.len() {
        a[n]=(1..=n).map(|k|k as f64*b[k]*a[n-k]).sum::<f64>()/n as f64;
    }
    a
}
fn prime(n: usize) -> bool { n>=2 && !(2..).take_while(|d| d<=&(n/d)).any(|d| n%d==0) }
fn gcd(mut a:usize,mut b:usize)->usize {while b!=0 {let r=a%b;a=b;b=r;}a}
fn mobius(n:usize)->i64 {let mut x=n;let mut sign=1;for p in 2..=n {if x%p==0 {x/=p;sign=-sign;if x%p==0{return 0;}}if x==1{break;}}sign}
fn ramanujan(q:usize,h:usize)->i64 {
    let g=gcd(q,h);(1..=g).filter(|d|g%d==0).map(|d|d as i64*mobius(q/d)).sum()
}
fn exact_weighted(counts:&[u64])->Vec<u64> {
    // For f=(1-z)^(-1), n v_n = sum_{d|n} d a_K(d).
    let mut w=vec![0;counts.len()];
    for d in 1..counts.len(){for n in (d..counts.len()).step_by(d){w[n]+=d as u64*counts[d];}}
    w
}
fn recover_counts(w:&[u64])->Vec<u64>{
    let mut a=vec![0;w.len()];
    for n in 1..w.len(){
        let x:i128=(1..=n).filter(|d|n%d==0).map(|d|mobius(n/d) as i128*w[d] as i128).sum();
        assert!(x>=0 && x%n as i128==0);
        a[n]=(x/n as i128) as u64;
    }
    a
}
fn counts_from_primes(primes:&[(usize,usize,usize)], max:usize)->Vec<u64>{
    let mut a=vec![0;max+1];a[1]=1;
    // Multiply by one geometric Euler factor for each prime ideal.
    for &(p,f,_) in primes {
        let norm=p.checked_pow(f as u32).unwrap();
        if norm>max {continue;}
        // Ascending n allows arbitrary powers of the current prime ideal.
        for n in norm..=max {if n%norm==0 {a[n]+=a[n/norm];}}
    }
    a
}
#[derive(Clone)]
struct Field{
    degree:usize, ideals:Vec<Option<u64>>, primes:Vec<(usize,usize,usize)>,
    w:Vec<Option<(f64,f64)>>
}
fn put<T>(slot:&mut Option<T>,value:T){assert!(slot.is_none(),"duplicate oracle row");*slot=Some(value);}
fn read_oracle()->String{
    if let Some(path)=env::args().nth(1){return fs::read_to_string(path).unwrap();}
    let gp=env::var("GP").unwrap_or_else(|_| "gp".into());
    let o=Command::new(gp).args(["-q","-f","oracle.gp"]).output().expect("run from computation/ with gp installed");
    assert!(o.status.success() && o.stderr.is_empty(),"PARI error: {}",String::from_utf8_lossy(&o.stderr));
    String::from_utf8(o.stdout).unwrap()
}
fn main(){
    let data=read_oracle();
    let mut raw=vec![None;N+1];let mut c_ref=vec![None;N+1];
    raw[0]=Some(1.0);c_ref[0]=Some(0.0);
    let mut g=vec![vec![None;N+1];3];
    let mut fields=vec![Field{degree:0,ideals:vec![None;M+1],primes:vec![],w:vec![None;N+1]};4];
    let mut end=false;
    for line in data.lines(){
        assert!(!end,"unexpected data after END");
        let v:Vec<_>=line.split(',').collect();
        let idx=|i:usize| v[i].parse::<usize>().unwrap();
        let val=|i:usize|v[i].parse::<f64>().unwrap();
        match v[0]{
            "C"=>{assert_eq!(v.len(),4);put(&mut c_ref[idx(1)],val(2));put(&mut raw[idx(1)],val(3));},
            "G"=>{assert_eq!(v.len(),5);put(&mut g[idx(1)-1][idx(2)],(val(3),val(4)));},
            "F"=>{assert_eq!(v.len(),3);let f=&mut fields[idx(1)-1];assert_eq!(f.degree,0);f.degree=idx(2);},
            "I"=>{assert_eq!(v.len(),4);put(&mut fields[idx(1)-1].ideals[idx(2)],v[3].parse().unwrap());},
            "P"=>{assert_eq!(v.len(),5);fields[idx(1)-1].primes.push((idx(2),idx(3),idx(4)));},
            "W"=>{assert_eq!(v.len(),5);put(&mut fields[idx(1)-1].w[idx(2)],(val(3),val(4)));},
            "END"=>{assert_eq!(v.len(),1);end=true;},
            _=>panic!("bad row: {line}")
        }
    }
    assert!(end);
    let a:Vec<_>=raw.into_iter().map(Option::unwrap).collect();
    let c:Vec<_>=c_ref.into_iter().map(Option::unwrap).collect();
    let from_raw=log_coeff(&a);
    let mut log_error: f64=0.0;let mut scaled_min=f64::INFINITY;let mut scaled_max=0.0_f64;
    for n in 1..=N{
        log_error=log_error.max(close(from_raw[n],c[n]));
        let t=n as f64*c[n];assert!(t>1.0/16.0 && t<2.0);
        scaled_min=scaled_min.min(t);scaled_max=scaled_max.max(t);
    }
    println!("kernel N={N} log_error={log_error:.6e} min_nC={scaled_min:.12} max_nC={scaled_max:.12}");
    let ones=vec![1.0;N+1];let mut bv=vec![from_raw];
    for j in 1..=3{
        let b=convolution(&ones,bv.last().unwrap());let aa=exp_coeff(&b);
        let mut e1=0.0_f64;let mut e2=0.0_f64;
        for n in 1..=N{let (br,ar)=g[j-1][n].unwrap();e1=e1.max(close(b[n],br));e2=e2.max(close(aa[n],ar));}
        println!("generation j={j} coefficients={N} log_error={e1:.6e} taylor_error={e2:.6e}");
        bv.push(b);
    }
    let mut max_prime=0.0_f64;let mut min_comp=f64::INFINITY;let mut min_eta=f64::INFINITY;let mut pc=0;let mut cc=0;
    for n in 2..=N {
        let delta=bv[1][n]-bv[0][n]-bv[0][1];
        let eta=bv[2][n]-2.0*bv[1][n]+bv[0][n];
        if prime(n){pc+=1;max_prime=max_prime.max(delta.abs()).max(eta.abs());assert!(delta.abs()<TOL && eta.abs()<TOL);}
        else{cc+=1;min_comp=min_comp.min(delta);min_eta=min_eta.min(eta);assert!(delta>1.0/(16.0*(n as f64).sqrt()) && eta>=c[1]-TOL);}
    }
    println!("prime primes={pc} composites={cc} max_prime_defect={max_prime:.6e} min_composite_delta={min_comp:.12} min_composite_eta={min_eta:.12}");
    // Inversion and exact ideal counts; compare with two GP representations.
    for (i,f) in fields.iter().enumerate(){
        assert_eq!(f.degree,[2,2,3,4][i]);
        for p in (2..=M).filter(|p|prime(*p)){
            let ef:usize=f.primes.iter().filter(|x|x.0==p).map(|x|x.1*x.2).sum();assert_eq!(ef,f.degree);
        }
        let counts=counts_from_primes(&f.primes,M);
        for n in 1..=M{assert_eq!(counts[n],f.ideals[n].unwrap());}
        assert_eq!(counts,recover_counts(&exact_weighted(&counts)));
        let mut residue_checks=0;
        for p in (2..=M).filter(|p|prime(*p)){
            let mut local=vec![1_i128];let mut power=p;
            while power<=M && local.len()<=f.degree {
                local.push(counts[power] as i128);power*=p;
            }
            let mut ell=vec![0_i128;local.len()];
            for k in 1..local.len(){
                ell[k]=k as i128*local[k]-(1..k).map(|r|ell[r]*local[k-r]).sum::<i128>();
                let recovered:i128=(1..=k).filter(|r|k%r==0).map(|r|mobius(k/r) as i128*ell[r]).sum();
                let expected=f.primes.iter().filter(|x|x.0==p && x.1==k).count() as i128;
                assert_eq!(recovered,k as i128*expected);residue_checks+=1;
            }
        }
        println!("field={} exact_residue_degree_checks={residue_checks}",i+1);
        let weights:Vec<_>=counts[..=N].iter().map(|x|*x as f64).collect();
        let b=convolution(&weights,&c);let a=exp_coeff(&b);
        let mut e1=0.0_f64;let mut e2=0.0_f64;let mut inv=vec![0.0;N+1];
        for n in 1..=N{
            let (br,ar)=f.w[n].unwrap();
            e1=e1.max(close(b[n],br));e2=e2.max(close(a[n],ar));
            inv[n]=(br-(1..n).filter(|d|n%d==0).map(|d|inv[d]*c[n/d]).sum::<f64>())/c[1];
            close(inv[n],weights[n]);
        }
        println!("field={} degree={} exact_counts={} weighted_coefficients={} log_error={e1:.6e} taylor_error={e2:.6e}",i+1,f.degree,M,N);
    }
    // Finite-support truncation C_d=0 for d>N. Two exact finite formulas,
    // compared in floating point, and a finite-window empirical mean.
    let alpha:Vec<f64>=(0..=N).map(|q|if q==0{0.0}else{(q..=N).step_by(q).map(|d|c[d]/d as f64).sum()}).collect();
    let sample=100_000;let mut b=vec![0.0;sample+31];
    for d in 1..=N {for n in (d..b.len()).step_by(d){b[n]+=c[d];}}
    for h in [0,1,2,6,30] {
        let mut density=0.0;for d in 1..=N {for e in 1..=N{let g=gcd(d,e);if h%g==0{density+=c[d]*c[e]*g as f64/(d*e) as f64;}}}
        let spectral:f64=(1..=N).map(|q|alpha[q]*alpha[q]*ramanujan(q,h) as f64).sum();
        close(density,spectral);
        let empirical:f64=(1..=sample).map(|n|b[n]*b[n+h]).sum::<f64>()/sample as f64;
        println!("correlation h={h} density={density:.12} spectrum={spectral:.12} empirical={empirical:.12} discrepancy={:.6e}",(empirical-density).abs());
    }
    println!("PASS");
}
#[cfg(test)]
mod tests{
    use super::*;
    #[test] fn exact_geometric_seed(){let a=vec![0,1,2,0,3,1,4];assert_eq!(recover_counts(&exact_weighted(&a)),a);}
    #[test] fn local_factors(){let p=vec![(2,1,2),(3,2,1),(5,1,1),(5,1,1)];let a=counts_from_primes(&p,30);assert_eq!((a[2],a[3],a[5],a[9],a[25]),(1,0,2,1,3));}
    #[test] #[should_panic] fn incorrect_oracle_rejected(){close(1.0,1.01);}
    #[test] fn convolution_and_recurrences(){let a=vec![1.,2.,3.,4.];let b=exp_coeff(&log_coeff(&a));for n in 0..a.len(){close(a[n],b[n]);}let o=vec![0.,1.,1.,1.];assert_eq!(convolution(&o,&o),vec![0.,1.,2.,2.]);}
}
