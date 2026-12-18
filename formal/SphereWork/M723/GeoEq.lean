import SphereWork.M723.GeoSpec

/-! # M723：有名结点的定义展开（由运算图生成，均为定义等式） -/

set_option maxRecDepth 20000

noncomputable section
namespace Sphere.Work.M723.R
open Sphere.Work.M723

theorem cy_eq (c : Ctr) : cy c = ((R.cx c) * (R.cd c)) - ((R.sx c) * (R.sd c)) := rfl
theorem sy_eq (c : Ctr) : sy c = ((R.sx c) * (R.cd c)) + ((R.cx c) * (R.sd c)) := rfl
theorem cz_eq (c : Ctr) : cz c = ((R.cy c) * (R.cf c)) - ((R.sy c) * (R.sf c)) := rfl
theorem sz_eq (c : Ctr) : sz c = ((R.sy c) * (R.cf c)) + ((R.cy c) * (R.sf c)) := rfl
theorem rXP_eq (c : Ctr) : rXP c = (R.rx c) + (R.rp c) := rfl
theorem rFQ_eq (c : Ctr) : rFQ c = (R.rf c) + (R.rq c) := rfl
theorem rXDQ_eq (c : Ctr) : rXDQ c = ((R.rx c) + (R.rd c)) + (R.rq c) := rfl
theorem rDFP_eq (c : Ctr) : rDFP c = ((R.rd c) + (R.rf c)) + (R.rp c) := rfl
theorem rDPQ_eq (c : Ctr) : rDPQ c = ((R.rd c) + (R.rp c)) + (R.rq c) := rfl
theorem rZ_eq (c : Ctr) : rZ c = ((R.rx c) + (R.rd c)) + (R.rf c) := rfl
theorem c2l_eq (c : Ctr) : c2l c = ((R.cl c) * (R.cl c)) - ((R.sl c) * (R.sl c)) := rfl
theorem s2l_eq (c : Ctr) : s2l c = ((2 : ℕ) : ℝ) * ((R.cl c) * (R.sl c)) := rfl
theorem g0_0_eq (c : Ctr) : g0_0 c = -(((2 : ℕ) : ℝ) * (R.s2l c)) := rfl
theorem loss0_eq (c : Ctr) : loss0 c = (((((2 : ℕ) : ℝ) * (R.rl c)) * (((2 : ℕ) : ℝ) * (R.rl c))) / 2) * (max 0 (min ((R.c2l c) + ((((2 : ℕ) : ℝ) * (R.rl c)) / ((3 : ℕ) : ℝ))) 1)) := rfl
theorem c2m_eq (c : Ctr) : c2m c = ((R.cm c) * (R.cm c)) - ((R.sm c) * (R.sm c)) := rfl
theorem s2m_eq (c : Ctr) : s2m c = ((2 : ℕ) : ℝ) * ((R.cm c) * (R.sm c)) := rfl
theorem g1_1_eq (c : Ctr) : g1_1 c = -(((2 : ℕ) : ℝ) * (R.s2m c)) := rfl
theorem loss1_eq (c : Ctr) : loss1 c = (((((2 : ℕ) : ℝ) * (R.rm c)) * (((2 : ℕ) : ℝ) * (R.rm c))) / 2) * (max 0 (min ((R.c2m c) + ((((2 : ℕ) : ℝ) * (R.rm c)) / ((3 : ℕ) : ℝ))) 1)) := rfl
theorem c2p_eq (c : Ctr) : c2p c = ((R.cp c) * (R.cp c)) - ((R.sp c) * (R.sp c)) := rfl
theorem s2p_eq (c : Ctr) : s2p c = ((2 : ℕ) : ℝ) * ((R.cp c) * (R.sp c)) := rfl
theorem g2_2_eq (c : Ctr) : g2_2 c = -(((2 : ℕ) : ℝ) * (R.s2p c)) := rfl
theorem loss2_eq (c : Ctr) : loss2 c = (((((2 : ℕ) : ℝ) * (R.rp c)) * (((2 : ℕ) : ℝ) * (R.rp c))) / 2) * (max 0 (min ((R.c2p c) + ((((2 : ℕ) : ℝ) * (R.rp c)) / ((3 : ℕ) : ℝ))) 1)) := rfl
theorem c2q_eq (c : Ctr) : c2q c = ((R.cq c) * (R.cq c)) - ((R.sq c) * (R.sq c)) := rfl
theorem s2q_eq (c : Ctr) : s2q c = ((2 : ℕ) : ℝ) * ((R.cq c) * (R.sq c)) := rfl
theorem g3_3_eq (c : Ctr) : g3_3 c = -(((2 : ℕ) : ℝ) * (R.s2q c)) := rfl
theorem loss3_eq (c : Ctr) : loss3 c = (((((2 : ℕ) : ℝ) * (R.rq c)) * (((2 : ℕ) : ℝ) * (R.rq c))) / 2) * (max 0 (min ((R.c2q c) + ((((2 : ℕ) : ℝ) * (R.rq c)) / ((3 : ℕ) : ℝ))) 1)) := rfl
theorem ab_eq (c : Ctr) : ab c = (R.cl c) * (R.cm c) := rfl
theorem AB_eq (c : Ctr) : AB c = (R.sl c) * (R.sm c) := rfl
theorem Ab_eq (c : Ctr) : Ab c = (R.sl c) * (R.cm c) := rfl
theorem aB_eq (c : Ctr) : aB c = (R.cl c) * (R.sm c) := rfl
theorem bA_eq (c : Ctr) : bA c = (R.cm c) * (R.sl c) := rfl
theorem abcz_eq (c : Ctr) : abcz c = (R.ab c) * (R.cz c) := rfl
theorem Gz_eq (c : Ctr) : Gz c = (R.ab c) * (R.sz c) := rfl
theorem t5_eq (c : Ctr) : t5 c = (-(R.abcz c)) - (R.AB c) := rfl
theorem xy5_eq (c : Ctr) : xy5 c = ((((R.AB c) * (R.cz c)) + (R.ab c)) * (R.rl c)) * (R.rm c) := rfl
theorem xz5_eq (c : Ctr) : xz5 c = (((R.Ab c) * (R.sz c)) * (R.rl c)) * (R.rZ c) := rfl
theorem yz5_eq (c : Ctr) : yz5 c = (((R.aB c) * (R.sz c)) * (R.rm c)) * (R.rZ c) := rfl
theorem g5_0_eq (c : Ctr) : g5_0 c = ((R.Ab c) * (R.cz c)) - (R.aB c) := rfl
theorem g5_1_eq (c : Ctr) : g5_1 c = ((R.aB c) * (R.cz c)) - (R.bA c) := rfl
theorem loss5_eq (c : Ctr) : loss5 c = min (((((R.rl c) + (R.rm c)) + (R.rZ c)) * (((R.rl c) + (R.rm c)) + (R.rZ c))) / 2) ((((((((R.rl c) * (R.rl c)) + ((R.rm c) * (R.rm c))) * (max (((0 : ℕ) : ℝ) / 2 ^ 64) (R.t5 c))) / 2) + ((((R.rZ c) * (R.rZ c)) * (max (((0 : ℕ) : ℝ) / 2 ^ 64) (-(R.abcz c)))) / 2)) + (max ((R.xy5 c) + (|((R.xz5 c) + (R.yz5 c))|)) ((-(R.xy5 c)) + (|((R.xz5 c) - (R.yz5 c))|)))) + ((((((R.rl c) + (R.rm c)) + (R.rZ c)) * (((R.rl c) + (R.rm c)) + (R.rZ c))) * (((R.rl c) + (R.rm c)) + (R.rZ c))) / ((6 : ℕ) : ℝ))) := rfl
theorem t4_eq (c : Ctr) : t4 c = (-(R.abcz c)) + (R.AB c) := rfl
theorem xy4_eq (c : Ctr) : xy4 c = ((((R.AB c) * (R.cz c)) - (R.ab c)) * (R.rl c)) * (R.rm c) := rfl
theorem xz4_eq (c : Ctr) : xz4 c = (((R.Ab c) * (R.sz c)) * (R.rl c)) * (R.rZ c) := rfl
theorem yz4_eq (c : Ctr) : yz4 c = (((R.aB c) * (R.sz c)) * (R.rm c)) * (R.rZ c) := rfl
theorem g4_0_eq (c : Ctr) : g4_0 c = ((R.Ab c) * (R.cz c)) + (R.aB c) := rfl
theorem g4_1_eq (c : Ctr) : g4_1 c = ((R.aB c) * (R.cz c)) + (R.bA c) := rfl
theorem loss4_eq (c : Ctr) : loss4 c = min (((((R.rl c) + (R.rm c)) + (R.rZ c)) * (((R.rl c) + (R.rm c)) + (R.rZ c))) / 2) ((((((((R.rl c) * (R.rl c)) + ((R.rm c) * (R.rm c))) * (max (((0 : ℕ) : ℝ) / 2 ^ 64) (R.t4 c))) / 2) + ((((R.rZ c) * (R.rZ c)) * (max (((0 : ℕ) : ℝ) / 2 ^ 64) (-(R.abcz c)))) / 2)) + (max ((R.xy4 c) + (|((R.xz4 c) + (R.yz4 c))|)) ((-(R.xy4 c)) + (|((R.xz4 c) - (R.yz4 c))|)))) + ((((((R.rl c) + (R.rm c)) + (R.rZ c)) * (((R.rl c) + (R.rm c)) + (R.rZ c))) * (((R.rl c) + (R.rm c)) + (R.rZ c))) / ((6 : ℕ) : ℝ))) := rfl
theorem cxmp_eq (c : Ctr) : cxmp c = ((R.cx c) * (R.cp c)) + ((R.sx c) * (R.sp c)) := rfl
theorem sxmp_eq (c : Ctr) : sxmp c = ((R.sx c) * (R.cp c)) - ((R.cx c) * (R.sp c)) := rfl
theorem cfmq_eq (c : Ctr) : cfmq c = ((R.cf c) * (R.cq c)) + ((R.sf c) * (R.sq c)) := rfl
theorem sfmq_eq (c : Ctr) : sfmq c = ((R.sf c) * (R.cq c)) - ((R.cf c) * (R.sq c)) := rfl
theorem cymq_eq (c : Ctr) : cymq c = ((R.cy c) * (R.cq c)) + ((R.sy c) * (R.sq c)) := rfl
theorem symq_eq (c : Ctr) : symq c = ((R.sy c) * (R.cq c)) - ((R.cy c) * (R.sq c)) := rfl
theorem cdf_eq (c : Ctr) : cdf c = ((R.cd c) * (R.cf c)) - ((R.sd c) * (R.sf c)) := rfl
theorem sdf_eq (c : Ctr) : sdf c = ((R.sd c) * (R.cf c)) + ((R.cd c) * (R.sf c)) := rfl
theorem cdfmp_eq (c : Ctr) : cdfmp c = ((R.cdf c) * (R.cp c)) + ((R.sdf c) * (R.sp c)) := rfl
theorem sdfmp_eq (c : Ctr) : sdfmp c = ((R.sdf c) * (R.cp c)) - ((R.cdf c) * (R.sp c)) := rfl
theorem h6_eq (c : Ctr) : h6 c = (R.cl c) * (R.cxmp c) := rfl
theorem u6_eq (c : Ctr) : u6 c = (R.cl c) * (R.sxmp c) := rfl
theorem v6_eq (c : Ctr) : v6 c = (R.sl c) * (R.cxmp c) := rfl
theorem n6_eq (c : Ctr) : n6 c = -(R.u6 c) := rfl
theorem gk6_eq (c : Ctr) : gk6 c = -(R.v6 c) := rfl
theorem gt6_eq (c : Ctr) : gt6 c = -(R.n6 c) := rfl
theorem w6_eq (c : Ctr) : w6 c = (R.sl c) * (R.sxmp c) := rfl
theorem loss6_eq (c : Ctr) : loss6 c = min ((((R.rl c) + (R.rXP c)) * ((R.rl c) + (R.rXP c))) / 2) (((((((R.rl c) * (R.rl c)) + ((R.rXP c) * (R.rXP c))) * (max (((0 : ℕ) : ℝ) / 2 ^ 64) (R.h6 c))) / 2) + (((R.rl c) * (R.rXP c)) * (|(R.w6 c)|))) + (((((R.rl c) + (R.rXP c)) * ((R.rl c) + (R.rXP c))) * ((R.rl c) + (R.rXP c))) / ((6 : ℕ) : ℝ))) := rfl
theorem h8_eq (c : Ctr) : h8 c = (R.cm c) * (R.cfmq c) := rfl
theorem u8_eq (c : Ctr) : u8 c = (R.cm c) * (R.sfmq c) := rfl
theorem v8_eq (c : Ctr) : v8 c = (R.sm c) * (R.cfmq c) := rfl
theorem n8_eq (c : Ctr) : n8 c = -(R.u8 c) := rfl
theorem gk8_eq (c : Ctr) : gk8 c = -(R.v8 c) := rfl
theorem gt8_eq (c : Ctr) : gt8 c = -(R.n8 c) := rfl
theorem w8_eq (c : Ctr) : w8 c = (R.sm c) * (R.sfmq c) := rfl
theorem loss8_eq (c : Ctr) : loss8 c = min ((((R.rm c) + (R.rFQ c)) * ((R.rm c) + (R.rFQ c))) / 2) (((((((R.rm c) * (R.rm c)) + ((R.rFQ c) * (R.rFQ c))) * (max (((0 : ℕ) : ℝ) / 2 ^ 64) (R.h8 c))) / 2) + (((R.rm c) * (R.rFQ c)) * (|(R.w8 c)|))) + (((((R.rm c) + (R.rFQ c)) * ((R.rm c) + (R.rFQ c))) * ((R.rm c) + (R.rFQ c))) / ((6 : ℕ) : ℝ))) := rfl
theorem h10_eq (c : Ctr) : h10 c = (R.cl c) * (R.cymq c) := rfl
theorem u10_eq (c : Ctr) : u10 c = (R.cl c) * (R.symq c) := rfl
theorem v10_eq (c : Ctr) : v10 c = (R.sl c) * (R.cymq c) := rfl
theorem t10_eq (c : Ctr) : t10 c = -(R.h10 c) := rfl
theorem gt10_eq (c : Ctr) : gt10 c = -(R.u10 c) := rfl
theorem w10_eq (c : Ctr) : w10 c = (R.sl c) * (R.symq c) := rfl
theorem loss10_eq (c : Ctr) : loss10 c = min ((((R.rl c) + (R.rXDQ c)) * ((R.rl c) + (R.rXDQ c))) / 2) (((((((R.rl c) * (R.rl c)) + ((R.rXDQ c) * (R.rXDQ c))) * (max (((0 : ℕ) : ℝ) / 2 ^ 64) (R.t10 c))) / 2) + (((R.rl c) * (R.rXDQ c)) * (|(R.w10 c)|))) + (((((R.rl c) + (R.rXDQ c)) * ((R.rl c) + (R.rXDQ c))) * ((R.rl c) + (R.rXDQ c))) / ((6 : ℕ) : ℝ))) := rfl
theorem h12_eq (c : Ctr) : h12 c = (R.cm c) * (R.cdfmp c) := rfl
theorem u12_eq (c : Ctr) : u12 c = (R.cm c) * (R.sdfmp c) := rfl
theorem v12_eq (c : Ctr) : v12 c = (R.sm c) * (R.cdfmp c) := rfl
theorem t12_eq (c : Ctr) : t12 c = -(R.h12 c) := rfl
theorem gt12_eq (c : Ctr) : gt12 c = -(R.u12 c) := rfl
theorem w12_eq (c : Ctr) : w12 c = (R.sm c) * (R.sdfmp c) := rfl
theorem loss12_eq (c : Ctr) : loss12 c = min ((((R.rm c) + (R.rDFP c)) * ((R.rm c) + (R.rDFP c))) / 2) (((((((R.rm c) * (R.rm c)) + ((R.rDFP c) * (R.rDFP c))) * (max (((0 : ℕ) : ℝ) / 2 ^ 64) (R.t12 c))) / 2) + (((R.rm c) * (R.rDFP c)) * (|(R.w12 c)|))) + (((((R.rm c) + (R.rDFP c)) * ((R.rm c) + (R.rDFP c))) * ((R.rm c) + (R.rDFP c))) / ((6 : ℕ) : ℝ))) := rfl
theorem cxpp_eq (c : Ctr) : cxpp c = ((R.cx c) * (R.cp c)) - ((R.sx c) * (R.sp c)) := rfl
theorem sxpp_eq (c : Ctr) : sxpp c = ((R.sx c) * (R.cp c)) + ((R.cx c) * (R.sp c)) := rfl
theorem cfpq_eq (c : Ctr) : cfpq c = ((R.cf c) * (R.cq c)) - ((R.sf c) * (R.sq c)) := rfl
theorem sfpq_eq (c : Ctr) : sfpq c = ((R.sf c) * (R.cq c)) + ((R.cf c) * (R.sq c)) := rfl
theorem cypq_eq (c : Ctr) : cypq c = ((R.cy c) * (R.cq c)) - ((R.sy c) * (R.sq c)) := rfl
theorem sypq_eq (c : Ctr) : sypq c = ((R.sy c) * (R.cq c)) + ((R.cy c) * (R.sq c)) := rfl
theorem cdfpp_eq (c : Ctr) : cdfpp c = ((R.cdf c) * (R.cp c)) - ((R.sdf c) * (R.sp c)) := rfl
theorem sdfpp_eq (c : Ctr) : sdfpp c = ((R.sdf c) * (R.cp c)) + ((R.cdf c) * (R.sp c)) := rfl
theorem h7_eq (c : Ctr) : h7 c = (R.cl c) * (R.cxpp c) := rfl
theorem u7_eq (c : Ctr) : u7 c = (R.cl c) * (R.sxpp c) := rfl
theorem v7_eq (c : Ctr) : v7 c = (R.sl c) * (R.cxpp c) := rfl
theorem n7_eq (c : Ctr) : n7 c = -(R.u7 c) := rfl
theorem gk7_eq (c : Ctr) : gk7 c = -(R.v7 c) := rfl
theorem w7_eq (c : Ctr) : w7 c = (R.sl c) * (R.sxpp c) := rfl
theorem loss7_eq (c : Ctr) : loss7 c = min ((((R.rl c) + (R.rXP c)) * ((R.rl c) + (R.rXP c))) / 2) (((((((R.rl c) * (R.rl c)) + ((R.rXP c) * (R.rXP c))) * (max (((0 : ℕ) : ℝ) / 2 ^ 64) (R.h7 c))) / 2) + (((R.rl c) * (R.rXP c)) * (|(R.w7 c)|))) + (((((R.rl c) + (R.rXP c)) * ((R.rl c) + (R.rXP c))) * ((R.rl c) + (R.rXP c))) / ((6 : ℕ) : ℝ))) := rfl
theorem h9_eq (c : Ctr) : h9 c = (R.cm c) * (R.cfpq c) := rfl
theorem u9_eq (c : Ctr) : u9 c = (R.cm c) * (R.sfpq c) := rfl
theorem v9_eq (c : Ctr) : v9 c = (R.sm c) * (R.cfpq c) := rfl
theorem n9_eq (c : Ctr) : n9 c = -(R.u9 c) := rfl
theorem gk9_eq (c : Ctr) : gk9 c = -(R.v9 c) := rfl
theorem w9_eq (c : Ctr) : w9 c = (R.sm c) * (R.sfpq c) := rfl
theorem loss9_eq (c : Ctr) : loss9 c = min ((((R.rm c) + (R.rFQ c)) * ((R.rm c) + (R.rFQ c))) / 2) (((((((R.rm c) * (R.rm c)) + ((R.rFQ c) * (R.rFQ c))) * (max (((0 : ℕ) : ℝ) / 2 ^ 64) (R.h9 c))) / 2) + (((R.rm c) * (R.rFQ c)) * (|(R.w9 c)|))) + (((((R.rm c) + (R.rFQ c)) * ((R.rm c) + (R.rFQ c))) * ((R.rm c) + (R.rFQ c))) / ((6 : ℕ) : ℝ))) := rfl
theorem h11_eq (c : Ctr) : h11 c = (R.cl c) * (R.cypq c) := rfl
theorem u11_eq (c : Ctr) : u11 c = (R.cl c) * (R.sypq c) := rfl
theorem v11_eq (c : Ctr) : v11 c = (R.sl c) * (R.cypq c) := rfl
theorem t11_eq (c : Ctr) : t11 c = -(R.h11 c) := rfl
theorem w11_eq (c : Ctr) : w11 c = (R.sl c) * (R.sypq c) := rfl
theorem loss11_eq (c : Ctr) : loss11 c = min ((((R.rl c) + (R.rXDQ c)) * ((R.rl c) + (R.rXDQ c))) / 2) (((((((R.rl c) * (R.rl c)) + ((R.rXDQ c) * (R.rXDQ c))) * (max (((0 : ℕ) : ℝ) / 2 ^ 64) (R.t11 c))) / 2) + (((R.rl c) * (R.rXDQ c)) * (|(R.w11 c)|))) + (((((R.rl c) + (R.rXDQ c)) * ((R.rl c) + (R.rXDQ c))) * ((R.rl c) + (R.rXDQ c))) / ((6 : ℕ) : ℝ))) := rfl
theorem h13_eq (c : Ctr) : h13 c = (R.cm c) * (R.cdfpp c) := rfl
theorem u13_eq (c : Ctr) : u13 c = (R.cm c) * (R.sdfpp c) := rfl
theorem v13_eq (c : Ctr) : v13 c = (R.sm c) * (R.cdfpp c) := rfl
theorem t13_eq (c : Ctr) : t13 c = -(R.h13 c) := rfl
theorem w13_eq (c : Ctr) : w13 c = (R.sm c) * (R.sdfpp c) := rfl
theorem loss13_eq (c : Ctr) : loss13 c = min ((((R.rm c) + (R.rDFP c)) * ((R.rm c) + (R.rDFP c))) / 2) (((((((R.rm c) * (R.rm c)) + ((R.rDFP c) * (R.rDFP c))) * (max (((0 : ℕ) : ℝ) / 2 ^ 64) (R.t13 c))) / 2) + (((R.rm c) * (R.rDFP c)) * (|(R.w13 c)|))) + (((((R.rm c) + (R.rDFP c)) * ((R.rm c) + (R.rDFP c))) * ((R.rm c) + (R.rDFP c))) / ((6 : ℕ) : ℝ))) := rfl
theorem cppq_eq (c : Ctr) : cppq c = ((R.cp c) * (R.cq c)) - ((R.sp c) * (R.sq c)) := rfl
theorem sppq_eq (c : Ctr) : sppq c = ((R.sp c) * (R.cq c)) + ((R.cp c) * (R.sq c)) := rfl
theorem cpmq_eq (c : Ctr) : cpmq c = ((R.cp c) * (R.cq c)) + ((R.sp c) * (R.sq c)) := rfl
theorem spmq_eq (c : Ctr) : spmq c = ((R.sp c) * (R.cq c)) - ((R.cp c) * (R.sq c)) := rfl
theorem ca16_eq (c : Ctr) : ca16 c = ((R.cd c) * (R.cpmq c)) + ((R.sd c) * (R.spmq c)) := rfl
theorem sa16_eq (c : Ctr) : sa16 c = ((R.sd c) * (R.cpmq c)) - ((R.cd c) * (R.spmq c)) := rfl
theorem t16_eq (c : Ctr) : t16 c = -(R.ca16 c) := rfl
theorem ns16_eq (c : Ctr) : ns16 c = -(R.sa16 c) := rfl
theorem loss16_eq (c : Ctr) : loss16 c = (((R.rDPQ c) * (R.rDPQ c)) / 2) * (max 0 (min ((R.t16 c) + ((R.rDPQ c) / ((3 : ℕ) : ℝ))) 1)) := rfl
theorem ca14_eq (c : Ctr) : ca14 c = ((R.cd c) * (R.cppq c)) + ((R.sd c) * (R.sppq c)) := rfl
theorem sa14_eq (c : Ctr) : sa14 c = ((R.sd c) * (R.cppq c)) - ((R.cd c) * (R.sppq c)) := rfl
theorem t14_eq (c : Ctr) : t14 c = -(R.ca14 c) := rfl
theorem ns14_eq (c : Ctr) : ns14 c = -(R.sa14 c) := rfl
theorem loss14_eq (c : Ctr) : loss14 c = (((R.rDPQ c) * (R.rDPQ c)) / 2) * (max 0 (min ((R.t14 c) + ((R.rDPQ c) / ((3 : ℕ) : ℝ))) 1)) := rfl
theorem ca17_eq (c : Ctr) : ca17 c = ((R.cd c) * (R.cpmq c)) - ((R.sd c) * (R.spmq c)) := rfl
theorem sa17_eq (c : Ctr) : sa17 c = ((R.sd c) * (R.cpmq c)) + ((R.cd c) * (R.spmq c)) := rfl
theorem t17_eq (c : Ctr) : t17 c = -(R.ca17 c) := rfl
theorem ns17_eq (c : Ctr) : ns17 c = -(R.sa17 c) := rfl
theorem loss17_eq (c : Ctr) : loss17 c = (((R.rDPQ c) * (R.rDPQ c)) / 2) * (max 0 (min ((R.t17 c) + ((R.rDPQ c) / ((3 : ℕ) : ℝ))) 1)) := rfl
theorem ca15_eq (c : Ctr) : ca15 c = ((R.cd c) * (R.cppq c)) - ((R.sd c) * (R.sppq c)) := rfl
theorem sa15_eq (c : Ctr) : sa15 c = ((R.sd c) * (R.cppq c)) + ((R.cd c) * (R.sppq c)) := rfl
theorem t15_eq (c : Ctr) : t15 c = -(R.ca15 c) := rfl
theorem loss15_eq (c : Ctr) : loss15 c = (((R.rDPQ c) * (R.rDPQ c)) / 2) * (max 0 (min ((R.t15 c) + ((R.rDPQ c) / ((3 : ℕ) : ℝ))) 1)) := rfl
theorem gr0_0_eq (c : Ctr) : gr0_0 c = (R.g0_0 c) * (R.rl c) := rfl
theorem E0_c_eq (c : Ctr) : E0_c c = ((((R.c2l c) - (R.loss0 c)) - (R.eps c)) - (R.de c)) - (R.gr0_0 c) := rfl
theorem E0_0_eq (c : Ctr) : E0_0 c = ((2 : ℕ) : ℝ) * (R.gr0_0 c) := rfl
theorem gr1_1_eq (c : Ctr) : gr1_1 c = (R.g1_1 c) * (R.rm c) := rfl
theorem E1_c_eq (c : Ctr) : E1_c c = ((((R.c2m c) - (R.loss1 c)) - (R.eps c)) - (R.de c)) - (R.gr1_1 c) := rfl
theorem E1_1_eq (c : Ctr) : E1_1 c = ((2 : ℕ) : ℝ) * (R.gr1_1 c) := rfl
theorem gr2_2_eq (c : Ctr) : gr2_2 c = (R.g2_2 c) * (R.rp c) := rfl
theorem E2_c_eq (c : Ctr) : E2_c c = ((((R.c2p c) - (R.loss2 c)) - (R.eps c)) - (R.de c)) - (R.gr2_2 c) := rfl
theorem E2_2_eq (c : Ctr) : E2_2 c = ((2 : ℕ) : ℝ) * (R.gr2_2 c) := rfl
theorem gr3_3_eq (c : Ctr) : gr3_3 c = (R.g3_3 c) * (R.rq c) := rfl
theorem E3_c_eq (c : Ctr) : E3_c c = ((((R.c2q c) - (R.loss3 c)) - (R.eps c)) - (R.de c)) - (R.gr3_3 c) := rfl
theorem E3_3_eq (c : Ctr) : E3_3 c = ((2 : ℕ) : ℝ) * (R.gr3_3 c) := rfl
theorem gr4_0_eq (c : Ctr) : gr4_0 c = (R.g4_0 c) * (R.rl c) := rfl
theorem gr4_1_eq (c : Ctr) : gr4_1 c = (R.g4_1 c) * (R.rm c) := rfl
theorem gr4_4_eq (c : Ctr) : gr4_4 c = (R.Gz c) * (R.rx c) := rfl
theorem gr4_5_eq (c : Ctr) : gr4_5 c = (R.Gz c) * (R.rd c) := rfl
theorem gr4_6_eq (c : Ctr) : gr4_6 c = (R.Gz c) * (R.rf c) := rfl
theorem E4_c_eq (c : Ctr) : E4_c c = ((((R.t4 c) - (R.loss4 c)) - (R.eps c)) - (R.de c)) - (((((R.gr4_0 c) + (R.gr4_1 c)) + (R.gr4_4 c)) + (R.gr4_5 c)) + (R.gr4_6 c)) := rfl
theorem E4_0_eq (c : Ctr) : E4_0 c = ((2 : ℕ) : ℝ) * (R.gr4_0 c) := rfl
theorem E4_1_eq (c : Ctr) : E4_1 c = ((2 : ℕ) : ℝ) * (R.gr4_1 c) := rfl
theorem E4_4_eq (c : Ctr) : E4_4 c = ((2 : ℕ) : ℝ) * (R.gr4_4 c) := rfl
theorem E4_5_eq (c : Ctr) : E4_5 c = ((2 : ℕ) : ℝ) * (R.gr4_5 c) := rfl
theorem E4_6_eq (c : Ctr) : E4_6 c = ((2 : ℕ) : ℝ) * (R.gr4_6 c) := rfl
theorem gr5_0_eq (c : Ctr) : gr5_0 c = (R.g5_0 c) * (R.rl c) := rfl
theorem gr5_1_eq (c : Ctr) : gr5_1 c = (R.g5_1 c) * (R.rm c) := rfl
theorem gr5_4_eq (c : Ctr) : gr5_4 c = (R.Gz c) * (R.rx c) := rfl
theorem gr5_5_eq (c : Ctr) : gr5_5 c = (R.Gz c) * (R.rd c) := rfl
theorem gr5_6_eq (c : Ctr) : gr5_6 c = (R.Gz c) * (R.rf c) := rfl
theorem E5_c_eq (c : Ctr) : E5_c c = ((((R.t5 c) - (R.loss5 c)) - (R.eps c)) - (R.de c)) - (((((R.gr5_0 c) + (R.gr5_1 c)) + (R.gr5_4 c)) + (R.gr5_5 c)) + (R.gr5_6 c)) := rfl
theorem E5_0_eq (c : Ctr) : E5_0 c = ((2 : ℕ) : ℝ) * (R.gr5_0 c) := rfl
theorem E5_1_eq (c : Ctr) : E5_1 c = ((2 : ℕ) : ℝ) * (R.gr5_1 c) := rfl
theorem E5_4_eq (c : Ctr) : E5_4 c = ((2 : ℕ) : ℝ) * (R.gr5_4 c) := rfl
theorem E5_5_eq (c : Ctr) : E5_5 c = ((2 : ℕ) : ℝ) * (R.gr5_5 c) := rfl
theorem E5_6_eq (c : Ctr) : E5_6 c = ((2 : ℕ) : ℝ) * (R.gr5_6 c) := rfl
theorem gr6_0_eq (c : Ctr) : gr6_0 c = (R.gk6 c) * (R.rl c) := rfl
theorem gr6_2_eq (c : Ctr) : gr6_2 c = (R.gt6 c) * (R.rp c) := rfl
theorem gr6_4_eq (c : Ctr) : gr6_4 c = (R.n6 c) * (R.rx c) := rfl
theorem E6_c_eq (c : Ctr) : E6_c c = ((((R.h6 c) - (R.loss6 c)) - (R.eps c)) - (R.de c)) - (((R.gr6_0 c) + (R.gr6_2 c)) + (R.gr6_4 c)) := rfl
theorem E6_0_eq (c : Ctr) : E6_0 c = ((2 : ℕ) : ℝ) * (R.gr6_0 c) := rfl
theorem E6_2_eq (c : Ctr) : E6_2 c = ((2 : ℕ) : ℝ) * (R.gr6_2 c) := rfl
theorem E6_4_eq (c : Ctr) : E6_4 c = ((2 : ℕ) : ℝ) * (R.gr6_4 c) := rfl
theorem gr7_0_eq (c : Ctr) : gr7_0 c = (R.gk7 c) * (R.rl c) := rfl
theorem gr7_2_eq (c : Ctr) : gr7_2 c = (R.n7 c) * (R.rp c) := rfl
theorem gr7_4_eq (c : Ctr) : gr7_4 c = (R.n7 c) * (R.rx c) := rfl
theorem E7_c_eq (c : Ctr) : E7_c c = ((((R.h7 c) - (R.loss7 c)) - (R.eps c)) - (R.de c)) - (((R.gr7_0 c) + (R.gr7_2 c)) + (R.gr7_4 c)) := rfl
theorem E7_0_eq (c : Ctr) : E7_0 c = ((2 : ℕ) : ℝ) * (R.gr7_0 c) := rfl
theorem E7_2_eq (c : Ctr) : E7_2 c = ((2 : ℕ) : ℝ) * (R.gr7_2 c) := rfl
theorem E7_4_eq (c : Ctr) : E7_4 c = ((2 : ℕ) : ℝ) * (R.gr7_4 c) := rfl
theorem gr8_1_eq (c : Ctr) : gr8_1 c = (R.gk8 c) * (R.rm c) := rfl
theorem gr8_3_eq (c : Ctr) : gr8_3 c = (R.gt8 c) * (R.rq c) := rfl
theorem gr8_6_eq (c : Ctr) : gr8_6 c = (R.n8 c) * (R.rf c) := rfl
theorem E8_c_eq (c : Ctr) : E8_c c = ((((R.h8 c) - (R.loss8 c)) - (R.eps c)) - (R.de c)) - (((R.gr8_1 c) + (R.gr8_3 c)) + (R.gr8_6 c)) := rfl
theorem E8_1_eq (c : Ctr) : E8_1 c = ((2 : ℕ) : ℝ) * (R.gr8_1 c) := rfl
theorem E8_3_eq (c : Ctr) : E8_3 c = ((2 : ℕ) : ℝ) * (R.gr8_3 c) := rfl
theorem E8_6_eq (c : Ctr) : E8_6 c = ((2 : ℕ) : ℝ) * (R.gr8_6 c) := rfl
theorem gr9_1_eq (c : Ctr) : gr9_1 c = (R.gk9 c) * (R.rm c) := rfl
theorem gr9_3_eq (c : Ctr) : gr9_3 c = (R.n9 c) * (R.rq c) := rfl
theorem gr9_6_eq (c : Ctr) : gr9_6 c = (R.n9 c) * (R.rf c) := rfl
theorem E9_c_eq (c : Ctr) : E9_c c = ((((R.h9 c) - (R.loss9 c)) - (R.eps c)) - (R.de c)) - (((R.gr9_1 c) + (R.gr9_3 c)) + (R.gr9_6 c)) := rfl
theorem E9_1_eq (c : Ctr) : E9_1 c = ((2 : ℕ) : ℝ) * (R.gr9_1 c) := rfl
theorem E9_3_eq (c : Ctr) : E9_3 c = ((2 : ℕ) : ℝ) * (R.gr9_3 c) := rfl
theorem E9_6_eq (c : Ctr) : E9_6 c = ((2 : ℕ) : ℝ) * (R.gr9_6 c) := rfl
theorem gr10_0_eq (c : Ctr) : gr10_0 c = (R.v10 c) * (R.rl c) := rfl
theorem gr10_3_eq (c : Ctr) : gr10_3 c = (R.gt10 c) * (R.rq c) := rfl
theorem gr10_4_eq (c : Ctr) : gr10_4 c = (R.u10 c) * (R.rx c) := rfl
theorem gr10_5_eq (c : Ctr) : gr10_5 c = (R.u10 c) * (R.rd c) := rfl
theorem E10_c_eq (c : Ctr) : E10_c c = ((((R.t10 c) - (R.loss10 c)) - (R.eps c)) - (R.de c)) - ((((R.gr10_0 c) + (R.gr10_3 c)) + (R.gr10_4 c)) + (R.gr10_5 c)) := rfl
theorem E10_0_eq (c : Ctr) : E10_0 c = ((2 : ℕ) : ℝ) * (R.gr10_0 c) := rfl
theorem E10_3_eq (c : Ctr) : E10_3 c = ((2 : ℕ) : ℝ) * (R.gr10_3 c) := rfl
theorem E10_4_eq (c : Ctr) : E10_4 c = ((2 : ℕ) : ℝ) * (R.gr10_4 c) := rfl
theorem E10_5_eq (c : Ctr) : E10_5 c = ((2 : ℕ) : ℝ) * (R.gr10_5 c) := rfl
theorem gr11_0_eq (c : Ctr) : gr11_0 c = (R.v11 c) * (R.rl c) := rfl
theorem gr11_3_eq (c : Ctr) : gr11_3 c = (R.u11 c) * (R.rq c) := rfl
theorem gr11_4_eq (c : Ctr) : gr11_4 c = (R.u11 c) * (R.rx c) := rfl
theorem gr11_5_eq (c : Ctr) : gr11_5 c = (R.u11 c) * (R.rd c) := rfl
theorem E11_c_eq (c : Ctr) : E11_c c = ((((R.t11 c) - (R.loss11 c)) - (R.eps c)) - (R.de c)) - ((((R.gr11_0 c) + (R.gr11_3 c)) + (R.gr11_4 c)) + (R.gr11_5 c)) := rfl
theorem E11_0_eq (c : Ctr) : E11_0 c = ((2 : ℕ) : ℝ) * (R.gr11_0 c) := rfl
theorem E11_3_eq (c : Ctr) : E11_3 c = ((2 : ℕ) : ℝ) * (R.gr11_3 c) := rfl
theorem E11_4_eq (c : Ctr) : E11_4 c = ((2 : ℕ) : ℝ) * (R.gr11_4 c) := rfl
theorem E11_5_eq (c : Ctr) : E11_5 c = ((2 : ℕ) : ℝ) * (R.gr11_5 c) := rfl
theorem gr12_1_eq (c : Ctr) : gr12_1 c = (R.v12 c) * (R.rm c) := rfl
theorem gr12_2_eq (c : Ctr) : gr12_2 c = (R.gt12 c) * (R.rp c) := rfl
theorem gr12_5_eq (c : Ctr) : gr12_5 c = (R.u12 c) * (R.rd c) := rfl
theorem gr12_6_eq (c : Ctr) : gr12_6 c = (R.u12 c) * (R.rf c) := rfl
theorem E12_c_eq (c : Ctr) : E12_c c = ((((R.t12 c) - (R.loss12 c)) - (R.eps c)) - (R.de c)) - ((((R.gr12_1 c) + (R.gr12_2 c)) + (R.gr12_5 c)) + (R.gr12_6 c)) := rfl
theorem E12_1_eq (c : Ctr) : E12_1 c = ((2 : ℕ) : ℝ) * (R.gr12_1 c) := rfl
theorem E12_2_eq (c : Ctr) : E12_2 c = ((2 : ℕ) : ℝ) * (R.gr12_2 c) := rfl
theorem E12_5_eq (c : Ctr) : E12_5 c = ((2 : ℕ) : ℝ) * (R.gr12_5 c) := rfl
theorem E12_6_eq (c : Ctr) : E12_6 c = ((2 : ℕ) : ℝ) * (R.gr12_6 c) := rfl
theorem gr13_1_eq (c : Ctr) : gr13_1 c = (R.v13 c) * (R.rm c) := rfl
theorem gr13_2_eq (c : Ctr) : gr13_2 c = (R.u13 c) * (R.rp c) := rfl
theorem gr13_5_eq (c : Ctr) : gr13_5 c = (R.u13 c) * (R.rd c) := rfl
theorem gr13_6_eq (c : Ctr) : gr13_6 c = (R.u13 c) * (R.rf c) := rfl
theorem E13_c_eq (c : Ctr) : E13_c c = ((((R.t13 c) - (R.loss13 c)) - (R.eps c)) - (R.de c)) - ((((R.gr13_1 c) + (R.gr13_2 c)) + (R.gr13_5 c)) + (R.gr13_6 c)) := rfl
theorem E13_1_eq (c : Ctr) : E13_1 c = ((2 : ℕ) : ℝ) * (R.gr13_1 c) := rfl
theorem E13_2_eq (c : Ctr) : E13_2 c = ((2 : ℕ) : ℝ) * (R.gr13_2 c) := rfl
theorem E13_5_eq (c : Ctr) : E13_5 c = ((2 : ℕ) : ℝ) * (R.gr13_5 c) := rfl
theorem E13_6_eq (c : Ctr) : E13_6 c = ((2 : ℕ) : ℝ) * (R.gr13_6 c) := rfl
theorem gr14_2_eq (c : Ctr) : gr14_2 c = (R.ns14 c) * (R.rp c) := rfl
theorem gr14_3_eq (c : Ctr) : gr14_3 c = (R.ns14 c) * (R.rq c) := rfl
theorem gr14_5_eq (c : Ctr) : gr14_5 c = (R.sa14 c) * (R.rd c) := rfl
theorem E14_c_eq (c : Ctr) : E14_c c = ((((R.t14 c) - (R.loss14 c)) - (R.eps c)) - (R.de c)) - (((R.gr14_2 c) + (R.gr14_3 c)) + (R.gr14_5 c)) := rfl
theorem E14_2_eq (c : Ctr) : E14_2 c = ((2 : ℕ) : ℝ) * (R.gr14_2 c) := rfl
theorem E14_3_eq (c : Ctr) : E14_3 c = ((2 : ℕ) : ℝ) * (R.gr14_3 c) := rfl
theorem E14_5_eq (c : Ctr) : E14_5 c = ((2 : ℕ) : ℝ) * (R.gr14_5 c) := rfl
theorem gr15_2_eq (c : Ctr) : gr15_2 c = (R.sa15 c) * (R.rp c) := rfl
theorem gr15_3_eq (c : Ctr) : gr15_3 c = (R.sa15 c) * (R.rq c) := rfl
theorem gr15_5_eq (c : Ctr) : gr15_5 c = (R.sa15 c) * (R.rd c) := rfl
theorem E15_c_eq (c : Ctr) : E15_c c = ((((R.t15 c) - (R.loss15 c)) - (R.eps c)) - (R.de c)) - (((R.gr15_2 c) + (R.gr15_3 c)) + (R.gr15_5 c)) := rfl
theorem E15_2_eq (c : Ctr) : E15_2 c = ((2 : ℕ) : ℝ) * (R.gr15_2 c) := rfl
theorem E15_3_eq (c : Ctr) : E15_3 c = ((2 : ℕ) : ℝ) * (R.gr15_3 c) := rfl
theorem E15_5_eq (c : Ctr) : E15_5 c = ((2 : ℕ) : ℝ) * (R.gr15_5 c) := rfl
theorem gr16_2_eq (c : Ctr) : gr16_2 c = (R.ns16 c) * (R.rp c) := rfl
theorem gr16_3_eq (c : Ctr) : gr16_3 c = (R.sa16 c) * (R.rq c) := rfl
theorem gr16_5_eq (c : Ctr) : gr16_5 c = (R.sa16 c) * (R.rd c) := rfl
theorem E16_c_eq (c : Ctr) : E16_c c = ((((R.t16 c) - (R.loss16 c)) - (R.eps c)) - (R.de c)) - (((R.gr16_2 c) + (R.gr16_3 c)) + (R.gr16_5 c)) := rfl
theorem E16_2_eq (c : Ctr) : E16_2 c = ((2 : ℕ) : ℝ) * (R.gr16_2 c) := rfl
theorem E16_3_eq (c : Ctr) : E16_3 c = ((2 : ℕ) : ℝ) * (R.gr16_3 c) := rfl
theorem E16_5_eq (c : Ctr) : E16_5 c = ((2 : ℕ) : ℝ) * (R.gr16_5 c) := rfl
theorem gr17_2_eq (c : Ctr) : gr17_2 c = (R.sa17 c) * (R.rp c) := rfl
theorem gr17_3_eq (c : Ctr) : gr17_3 c = (R.ns17 c) * (R.rq c) := rfl
theorem gr17_5_eq (c : Ctr) : gr17_5 c = (R.sa17 c) * (R.rd c) := rfl
theorem E17_c_eq (c : Ctr) : E17_c c = ((((R.t17 c) - (R.loss17 c)) - (R.eps c)) - (R.de c)) - (((R.gr17_2 c) + (R.gr17_3 c)) + (R.gr17_5 c)) := rfl
theorem E17_2_eq (c : Ctr) : E17_2 c = ((2 : ℕ) : ℝ) * (R.gr17_2 c) := rfl
theorem E17_3_eq (c : Ctr) : E17_3 c = ((2 : ℕ) : ℝ) * (R.gr17_3 c) := rfl
theorem E17_5_eq (c : Ctr) : E17_5 c = ((2 : ℕ) : ℝ) * (R.gr17_5 c) := rfl
theorem aa_eq (c : Ctr) : aa c = (R.cl c) * (R.cl c) := rfl
theorem bb_eq (c : Ctr) : bb c = (R.cm c) * (R.cm c) := rfl
theorem Rm_eq (c : Ctr) : Rm c = ((R.aa c) + (R.bb c)) - (R.twothirds c) := rfl
theorem Hm_eq (c : Ctr) : Hm c = (((R.cl c) - ((R.cm c) * (R.cz c))) + ((R.cp c) * (R.cx c))) - ((R.cq c) * (R.cy c)) := rfl
theorem Km_eq (c : Ctr) : Km c = ((-((R.cm c) * (R.sz c))) + ((R.cp c) * (R.sx c))) - ((R.cq c) * (R.sy c)) := rfl
theorem ccz_eq (c : Ctr) : ccz c = ((R.cz c) * (R.cz c)) - ((R.sz c) * (R.sz c)) := rfl
theorem ssz_eq (c : Ctr) : ssz c = ((2 : ℕ) : ℝ) * ((R.cz c) * (R.sz c)) := rfl
theorem ccx_eq (c : Ctr) : ccx c = ((R.cx c) * (R.cx c)) - ((R.sx c) * (R.sx c)) := rfl
theorem ssx_eq (c : Ctr) : ssx c = ((2 : ℕ) : ℝ) * ((R.cx c) * (R.sx c)) := rfl
theorem ccy_eq (c : Ctr) : ccy c = ((R.cy c) * (R.cy c)) - ((R.sy c) * (R.sy c)) := rfl
theorem ssy_eq (c : Ctr) : ssy c = ((2 : ℕ) : ℝ) * ((R.cy c) * (R.sy c)) := rfl
theorem Sm_eq (c : Ctr) : Sm c = (((R.aa c) + ((R.bb c) * (R.ccz c))) + ((R.c2p c) * (R.ccx c))) + ((R.c2q c) * (R.ccy c)) := rfl
theorem Cm_eq (c : Ctr) : Cm c = (((R.bb c) * (R.ssz c)) + ((R.c2p c) * (R.ssx c))) + ((R.c2q c) * (R.ssy c)) := rfl
theorem bsz_eq (c : Ctr) : bsz c = (R.cm c) * (R.sz c) := rfl
theorem bcz_eq (c : Ctr) : bcz c = (R.cm c) * (R.cz c) := rfl
theorem er01_eq (c : Ctr) : er01 c = (((((R.rl c) * (R.rl c)) + (((R.rm c) + (R.rZ c)) * ((R.rm c) + (R.rZ c)))) + (((R.rp c) + (R.rx c)) * ((R.rp c) + (R.rx c)))) + ((((R.rq c) + (R.rx c)) + (R.rd c)) * (((R.rq c) + (R.rx c)) + (R.rd c)))) / 2 := rfl
theorem er2_eq (c : Ctr) : er2 c = ((R.rl c) * (R.rl c)) + ((R.rm c) * (R.rm c)) := rfl
theorem er34_eq (c : Ctr) : er34 c = (((((R.rl c) * (R.rl c)) + ((R.rm c) * (R.rm c))) + (((2 : ℕ) : ℝ) * ((R.rm c) * (R.rZ c)))) + (((2 : ℕ) : ℝ) * ((R.rZ c) * (R.rZ c)))) + (((2 : ℕ) : ℝ) * ((((R.rp c) + (R.rx c)) * ((R.rp c) + (R.rx c))) + ((((R.rq c) + (R.rx c)) + (R.rd c)) * (((R.rq c) + (R.rx c)) + (R.rd c))))) := rfl
theorem mg0_0_eq (c : Ctr) : mg0_0 c = (-(R.sl c)) * (R.rl c) := rfl
theorem mg0_1_eq (c : Ctr) : mg0_1 c = ((R.sm c) * (R.cz c)) * (R.rm c) := rfl
theorem mg0_2_eq (c : Ctr) : mg0_2 c = (-((R.sp c) * (R.cx c))) * (R.rp c) := rfl
theorem mg0_3_eq (c : Ctr) : mg0_3 c = ((R.sq c) * (R.cy c)) * (R.rq c) := rfl
theorem mg0_4_eq (c : Ctr) : mg0_4 c = (-(R.Km c)) * (R.rx c) := rfl
theorem mg0_5_eq (c : Ctr) : mg0_5 c = (((R.cq c) * (R.sy c)) + (R.bsz c)) * (R.rd c) := rfl
theorem mg0_6_eq (c : Ctr) : mg0_6 c = (R.bsz c) * (R.rf c) := rfl
theorem M0_c_eq (c : Ctr) : M0_c c = ((R.Hm c) - (((((((R.mg0_0 c) + (R.mg0_1 c)) + (R.mg0_2 c)) + (R.mg0_3 c)) + (R.mg0_4 c)) + (R.mg0_5 c)) + (R.mg0_6 c))) * (R.n24 c) := rfl
theorem M0_0_eq (c : Ctr) : M0_0 c = (((2 : ℕ) : ℝ) * (R.mg0_0 c)) * (R.n24 c) := rfl
theorem M0_1_eq (c : Ctr) : M0_1 c = (((2 : ℕ) : ℝ) * (R.mg0_1 c)) * (R.n24 c) := rfl
theorem M0_2_eq (c : Ctr) : M0_2 c = (((2 : ℕ) : ℝ) * (R.mg0_2 c)) * (R.n24 c) := rfl
theorem M0_3_eq (c : Ctr) : M0_3 c = (((2 : ℕ) : ℝ) * (R.mg0_3 c)) * (R.n24 c) := rfl
theorem M0_4_eq (c : Ctr) : M0_4 c = (((2 : ℕ) : ℝ) * (R.mg0_4 c)) * (R.n24 c) := rfl
theorem M0_5_eq (c : Ctr) : M0_5 c = (((2 : ℕ) : ℝ) * (R.mg0_5 c)) * (R.n24 c) := rfl
theorem M0_6_eq (c : Ctr) : M0_6 c = (((2 : ℕ) : ℝ) * (R.mg0_6 c)) * (R.n24 c) := rfl
theorem Er0_eq (c : Ctr) : Er0 c = (((R.er01 c) * (R.n24 c)) + (R.eps c)) + (R.dm c) := rfl
theorem mg1_1_eq (c : Ctr) : mg1_1 c = ((R.sm c) * (R.sz c)) * (R.rm c) := rfl
theorem mg1_2_eq (c : Ctr) : mg1_2 c = (-((R.sp c) * (R.sx c))) * (R.rp c) := rfl
theorem mg1_3_eq (c : Ctr) : mg1_3 c = ((R.sq c) * (R.sy c)) * (R.rq c) := rfl
theorem mg1_4_eq (c : Ctr) : mg1_4 c = ((R.Hm c) - (R.cl c)) * (R.rx c) := rfl
theorem mg1_5_eq (c : Ctr) : mg1_5 c = ((-((R.cq c) * (R.cy c))) - (R.bcz c)) * (R.rd c) := rfl
theorem mg1_6_eq (c : Ctr) : mg1_6 c = (-(R.bcz c)) * (R.rf c) := rfl
theorem M1_c_eq (c : Ctr) : M1_c c = ((R.Km c) - ((((((R.mg1_1 c) + (R.mg1_2 c)) + (R.mg1_3 c)) + (R.mg1_4 c)) + (R.mg1_5 c)) + (R.mg1_6 c))) * (R.n24 c) := rfl
theorem M1_1_eq (c : Ctr) : M1_1 c = (((2 : ℕ) : ℝ) * (R.mg1_1 c)) * (R.n24 c) := rfl
theorem M1_2_eq (c : Ctr) : M1_2 c = (((2 : ℕ) : ℝ) * (R.mg1_2 c)) * (R.n24 c) := rfl
theorem M1_3_eq (c : Ctr) : M1_3 c = (((2 : ℕ) : ℝ) * (R.mg1_3 c)) * (R.n24 c) := rfl
theorem M1_4_eq (c : Ctr) : M1_4 c = (((2 : ℕ) : ℝ) * (R.mg1_4 c)) * (R.n24 c) := rfl
theorem M1_5_eq (c : Ctr) : M1_5 c = (((2 : ℕ) : ℝ) * (R.mg1_5 c)) * (R.n24 c) := rfl
theorem M1_6_eq (c : Ctr) : M1_6 c = (((2 : ℕ) : ℝ) * (R.mg1_6 c)) * (R.n24 c) := rfl
theorem Er1_eq (c : Ctr) : Er1 c = (((R.er01 c) * (R.n24 c)) + (R.eps c)) + (R.dm c) := rfl
theorem mg2_0_eq (c : Ctr) : mg2_0 c = (-(R.s2l c)) * (R.rl c) := rfl
theorem mg2_1_eq (c : Ctr) : mg2_1 c = (-(R.s2m c)) * (R.rm c) := rfl
theorem M2_c_eq (c : Ctr) : M2_c c = ((R.Rm c) - ((R.mg2_0 c) + (R.mg2_1 c))) * (R.n16 c) := rfl
theorem M2_0_eq (c : Ctr) : M2_0 c = (((2 : ℕ) : ℝ) * (R.mg2_0 c)) * (R.n16 c) := rfl
theorem M2_1_eq (c : Ctr) : M2_1 c = (((2 : ℕ) : ℝ) * (R.mg2_1 c)) * (R.n16 c) := rfl
theorem Er2_eq (c : Ctr) : Er2 c = (((R.er2 c) * (R.n16 c)) + (R.eps c)) + (R.dm c) := rfl
theorem mg3_0_eq (c : Ctr) : mg3_0 c = (-(R.s2l c)) * (R.rl c) := rfl
theorem mg3_1_eq (c : Ctr) : mg3_1 c = (-((R.s2m c) * (R.ccz c))) * (R.rm c) := rfl
theorem mg3_2_eq (c : Ctr) : mg3_2 c = (-(((2 : ℕ) : ℝ) * ((R.s2p c) * (R.ccx c)))) * (R.rp c) := rfl
theorem mg3_3_eq (c : Ctr) : mg3_3 c = (-(((2 : ℕ) : ℝ) * ((R.s2q c) * (R.ccy c)))) * (R.rq c) := rfl
theorem mg3_4_eq (c : Ctr) : mg3_4 c = (-(((2 : ℕ) : ℝ) * (R.Cm c))) * (R.rx c) := rfl
theorem mg3_5_eq (c : Ctr) : mg3_5 c = (-(((2 : ℕ) : ℝ) * ((R.Cm c) - ((R.c2p c) * (R.ssx c))))) * (R.rd c) := rfl
theorem mg3_6_eq (c : Ctr) : mg3_6 c = (-(((2 : ℕ) : ℝ) * ((R.bb c) * (R.ssz c)))) * (R.rf c) := rfl
theorem M3_c_eq (c : Ctr) : M3_c c = ((R.Sm c) - (((((((R.mg3_0 c) + (R.mg3_1 c)) + (R.mg3_2 c)) + (R.mg3_3 c)) + (R.mg3_4 c)) + (R.mg3_5 c)) + (R.mg3_6 c))) * (R.n48 c) := rfl
theorem M3_0_eq (c : Ctr) : M3_0 c = (((2 : ℕ) : ℝ) * (R.mg3_0 c)) * (R.n48 c) := rfl
theorem M3_1_eq (c : Ctr) : M3_1 c = (((2 : ℕ) : ℝ) * (R.mg3_1 c)) * (R.n48 c) := rfl
theorem M3_2_eq (c : Ctr) : M3_2 c = (((2 : ℕ) : ℝ) * (R.mg3_2 c)) * (R.n48 c) := rfl
theorem M3_3_eq (c : Ctr) : M3_3 c = (((2 : ℕ) : ℝ) * (R.mg3_3 c)) * (R.n48 c) := rfl
theorem M3_4_eq (c : Ctr) : M3_4 c = (((2 : ℕ) : ℝ) * (R.mg3_4 c)) * (R.n48 c) := rfl
theorem M3_5_eq (c : Ctr) : M3_5 c = (((2 : ℕ) : ℝ) * (R.mg3_5 c)) * (R.n48 c) := rfl
theorem M3_6_eq (c : Ctr) : M3_6 c = (((2 : ℕ) : ℝ) * (R.mg3_6 c)) * (R.n48 c) := rfl
theorem Er3_eq (c : Ctr) : Er3 c = (((R.er34 c) * (R.n48 c)) + (R.eps c)) + (R.dm c) := rfl
theorem mg4_1_eq (c : Ctr) : mg4_1 c = (-((R.s2m c) * (R.ssz c))) * (R.rm c) := rfl
theorem mg4_2_eq (c : Ctr) : mg4_2 c = (-(((2 : ℕ) : ℝ) * ((R.s2p c) * (R.ssx c)))) * (R.rp c) := rfl
theorem mg4_3_eq (c : Ctr) : mg4_3 c = (-(((2 : ℕ) : ℝ) * ((R.s2q c) * (R.ssy c)))) * (R.rq c) := rfl
theorem mg4_4_eq (c : Ctr) : mg4_4 c = (((2 : ℕ) : ℝ) * ((R.Sm c) - (R.aa c))) * (R.rx c) := rfl
theorem mg4_5_eq (c : Ctr) : mg4_5 c = (((2 : ℕ) : ℝ) * (((R.Sm c) - (R.aa c)) - ((R.c2p c) * (R.ccx c)))) * (R.rd c) := rfl
theorem mg4_6_eq (c : Ctr) : mg4_6 c = (((2 : ℕ) : ℝ) * ((R.bb c) * (R.ccz c))) * (R.rf c) := rfl
theorem M4_c_eq (c : Ctr) : M4_c c = ((R.Cm c) - ((((((R.mg4_1 c) + (R.mg4_2 c)) + (R.mg4_3 c)) + (R.mg4_4 c)) + (R.mg4_5 c)) + (R.mg4_6 c))) * (R.n48 c) := rfl
theorem M4_1_eq (c : Ctr) : M4_1 c = (((2 : ℕ) : ℝ) * (R.mg4_1 c)) * (R.n48 c) := rfl
theorem M4_2_eq (c : Ctr) : M4_2 c = (((2 : ℕ) : ℝ) * (R.mg4_2 c)) * (R.n48 c) := rfl
theorem M4_3_eq (c : Ctr) : M4_3 c = (((2 : ℕ) : ℝ) * (R.mg4_3 c)) * (R.n48 c) := rfl
theorem M4_4_eq (c : Ctr) : M4_4 c = (((2 : ℕ) : ℝ) * (R.mg4_4 c)) * (R.n48 c) := rfl
theorem M4_5_eq (c : Ctr) : M4_5 c = (((2 : ℕ) : ℝ) * (R.mg4_5 c)) * (R.n48 c) := rfl
theorem M4_6_eq (c : Ctr) : M4_6 c = (((2 : ℕ) : ℝ) * (R.mg4_6 c)) * (R.n48 c) := rfl
theorem Er4_eq (c : Ctr) : Er4 c = (((R.er34 c) * (R.n48 c)) + (R.eps c)) + (R.dm c) := rfl
theorem lol_eq (c : Ctr) : lol c = ((((R.cl c) * (R.chl c)) - ((R.sl c) * (R.shl c))) - (R.eps c)) - (R.dc c) := rfl
theorem hil_eq (c : Ctr) : hil c = ((((R.cl c) * (R.chl c)) + ((R.sl c) * (R.shl c))) + (R.eps c)) + (R.dc c) := rfl
theorem lom_eq (c : Ctr) : lom c = ((((R.cm c) * (R.chm c)) - ((R.sm c) * (R.shm c))) - (R.eps c)) - (R.dc c) := rfl
theorem him_eq (c : Ctr) : him c = ((((R.cm c) * (R.chm c)) + ((R.sm c) * (R.shm c))) + (R.eps c)) + (R.dc c) := rfl
theorem lop_eq (c : Ctr) : lop c = ((((R.cp c) * (R.chp c)) - ((R.sp c) * (R.shp c))) - (R.eps c)) - (R.dc c) := rfl
theorem hip_eq (c : Ctr) : hip c = ((((R.cp c) * (R.chp c)) + ((R.sp c) * (R.shp c))) + (R.eps c)) + (R.dc c) := rfl
theorem loq_eq (c : Ctr) : loq c = ((((R.cq c) * (R.chq c)) - ((R.sq c) * (R.shq c))) - (R.eps c)) - (R.dc c) := rfl
theorem hiq_eq (c : Ctr) : hiq c = ((((R.cq c) * (R.chq c)) + ((R.sq c) * (R.shq c))) + (R.eps c)) + (R.dc c) := rfl
theorem spA1_eq (c : Ctr) : spA1 c = (((R.cl c) * (R.chl c)) - ((R.sl c) * (R.shl c))) - (R.dc c) := rfl
theorem cpx_eq (c : Ctr) : cpx c = ((R.cp c) * (R.cx c)) + ((R.sp c) * (R.sx c)) := rfl
theorem spx_eq (c : Ctr) : spx c = ((R.sp c) * (R.cx c)) - ((R.cp c) * (R.sx c)) := rfl
theorem cPX_eq (c : Ctr) : cPX c = ((R.chp c) * (R.chx c)) - ((R.shp c) * (R.shx c)) := rfl
theorem sPX_eq (c : Ctr) : sPX c = ((R.shp c) * (R.chx c)) + ((R.chp c) * (R.shx c)) := rfl
theorem spA2_eq (c : Ctr) : spA2 c = (((R.cpx c) * (R.cPX c)) - ((R.spx c) * (R.sPX c))) - (R.dc c) := rfl
theorem spB1_eq (c : Ctr) : spB1 c = (((R.cm c) * (R.chm c)) - ((R.sm c) * (R.shm c))) - (R.dc c) := rfl
theorem cFQ_eq (c : Ctr) : cFQ c = ((R.chf c) * (R.chq c)) - ((R.shf c) * (R.shq c)) := rfl
theorem sFQ_eq (c : Ctr) : sFQ c = ((R.shf c) * (R.chq c)) + ((R.chf c) * (R.shq c)) := rfl
theorem spB2P_eq (c : Ctr) : spB2P c = (((R.cfmq c) * (R.cFQ c)) - ((|(R.sfmq c)|) * (R.sFQ c))) - (R.dc c) := rfl
theorem spB2N_eq (c : Ctr) : spB2N c = (((R.cfpq c) * (R.cFQ c)) - ((|(-(R.sfpq c))|) * (R.sFQ c))) - (R.dc c) := rfl

end Sphere.Work.M723.R

