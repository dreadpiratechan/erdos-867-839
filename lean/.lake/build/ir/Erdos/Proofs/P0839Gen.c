// Lean compiler output
// Module: Erdos.Proofs.P0839Gen
// Imports: public import Init public import Mathlib public import Erdos.Proofs.P0839 public import Erdos.Proofs.P0867Gen
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
LEAN_EXPORT lean_object* lp_erdos867839_Erdos839Gen_qseq___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_erdos867839_Erdos839Gen_qseq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_erdos867839_Erdos839Gen_Ebd(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_erdos867839_Erdos839Gen_Nn___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_erdos867839_Erdos839Gen_Mm(lean_object*);
LEAN_EXPORT lean_object* lp_erdos867839_Erdos839Gen_levA(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_erdos867839_Erdos839Gen_Nn(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_erdos867839_Erdos839Gen_Ebd___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_erdos867839_Erdos839Gen_levA___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_erdos867839_Erdos839Gen_Wd___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_erdos867839___private_Erdos_Proofs_P0839Gen_0__Erdos839Gen_levA_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_erdos867839___private_Erdos_Proofs_P0839Gen_0__Erdos839Gen_levA_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_erdos867839_Erdos839Gen_Wd(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_erdos867839_Erdos839Gen_Pb(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_erdos867839___private_Erdos_Proofs_P0839Gen_0__Erdos839Gen_levA_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_erdos867839_Erdos839Gen_Mm___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_erdos867839_Erdos839Gen_Pb___boxed(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_erdos867839___private_Erdos_Proofs_P0839Gen_0__Erdos839Gen_levA_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_erdos867839_Erdos839Gen_levA(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; uint8_t x_6; 
x_5 = lean_unsigned_to_nat(0u);
x_6 = lean_nat_dec_eq(x_4, x_5);
if (x_6 == 1)
{
return x_5;
}
else
{
lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; 
x_7 = lean_unsigned_to_nat(1u);
x_8 = lean_nat_sub(x_4, x_7);
x_9 = lp_erdos867839_Erdos839Gen_levA(x_1, x_2, x_3, x_8);
lean_dec(x_8);
x_10 = lean_nat_add(x_3, x_9);
lean_dec(x_9);
x_11 = lean_nat_mul(x_2, x_10);
lean_dec(x_10);
x_12 = lean_nat_add(x_1, x_11);
lean_dec(x_11);
return x_12;
}
}
}
LEAN_EXPORT lean_object* lp_erdos867839_Erdos839Gen_levA___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = lp_erdos867839_Erdos839Gen_levA(x_1, x_2, x_3, x_4);
lean_dec(x_4);
lean_dec(x_3);
lean_dec(x_2);
lean_dec(x_1);
return x_5;
}
}
LEAN_EXPORT lean_object* lp_erdos867839___private_Erdos_Proofs_P0839Gen_0__Erdos839Gen_levA_match__1_splitter___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; uint8_t x_5; 
x_4 = lean_unsigned_to_nat(0u);
x_5 = lean_nat_dec_eq(x_1, x_4);
if (x_5 == 1)
{
lean_object* x_6; lean_object* x_7; 
lean_dec(x_3);
x_6 = lean_box(0);
x_7 = lean_apply_1(x_2, x_6);
return x_7;
}
else
{
lean_object* x_8; lean_object* x_9; lean_object* x_10; 
lean_dec(x_2);
x_8 = lean_unsigned_to_nat(1u);
x_9 = lean_nat_sub(x_1, x_8);
x_10 = lean_apply_1(x_3, x_9);
return x_10;
}
}
}
LEAN_EXPORT lean_object* lp_erdos867839___private_Erdos_Proofs_P0839Gen_0__Erdos839Gen_levA_match__1_splitter(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = lp_erdos867839___private_Erdos_Proofs_P0839Gen_0__Erdos839Gen_levA_match__1_splitter___redArg(x_2, x_3, x_4);
return x_5;
}
}
LEAN_EXPORT lean_object* lp_erdos867839___private_Erdos_Proofs_P0839Gen_0__Erdos839Gen_levA_match__1_splitter___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = lp_erdos867839___private_Erdos_Proofs_P0839Gen_0__Erdos839Gen_levA_match__1_splitter(x_1, x_2, x_3, x_4);
lean_dec(x_2);
return x_5;
}
}
LEAN_EXPORT lean_object* lp_erdos867839___private_Erdos_Proofs_P0839Gen_0__Erdos839Gen_levA_match__1_splitter___redArg___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = lp_erdos867839___private_Erdos_Proofs_P0839Gen_0__Erdos839Gen_levA_match__1_splitter___redArg(x_1, x_2, x_3);
lean_dec(x_1);
return x_4;
}
}
LEAN_EXPORT lean_object* lp_erdos867839_Erdos839Gen_Ebd(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; lean_object* x_14; lean_object* x_15; lean_object* x_16; lean_object* x_17; 
x_3 = lean_ctor_get(x_1, 0);
x_4 = lean_ctor_get(x_1, 3);
x_5 = lean_ctor_get(x_1, 4);
x_6 = lean_unsigned_to_nat(1u);
x_7 = lean_nat_add(x_4, x_6);
x_8 = lean_nat_add(x_2, x_7);
x_9 = lean_nat_mul(x_8, x_8);
lean_dec(x_8);
x_10 = lean_nat_mul(x_7, x_7);
lean_dec(x_7);
x_11 = lean_unsigned_to_nat(2u);
x_12 = lean_nat_mul(x_11, x_3);
x_13 = lean_nat_add(x_5, x_6);
x_14 = lp_erdos867839_Erdos839Gen_levA(x_9, x_10, x_12, x_13);
lean_dec(x_13);
x_15 = lean_nat_add(x_12, x_14);
lean_dec(x_14);
lean_dec(x_12);
x_16 = lean_nat_mul(x_10, x_15);
lean_dec(x_15);
lean_dec(x_10);
x_17 = lean_nat_add(x_9, x_16);
lean_dec(x_16);
lean_dec(x_9);
return x_17;
}
}
LEAN_EXPORT lean_object* lp_erdos867839_Erdos839Gen_Ebd___boxed(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = lp_erdos867839_Erdos839Gen_Ebd(x_1, x_2);
lean_dec(x_2);
lean_dec_ref(x_1);
return x_3;
}
}
LEAN_EXPORT lean_object* lp_erdos867839_Erdos839Gen_Mm(lean_object* x_1) {
_start:
{
lean_object* x_2; lean_object* x_3; lean_object* x_4; lean_object* x_5; lean_object* x_6; 
x_2 = lean_ctor_get(x_1, 0);
x_3 = lean_ctor_get(x_1, 5);
x_4 = lean_unsigned_to_nat(2u);
x_5 = lean_nat_mul(x_4, x_2);
x_6 = lean_nat_mul(x_5, x_3);
lean_dec(x_5);
return x_6;
}
}
LEAN_EXPORT lean_object* lp_erdos867839_Erdos839Gen_Mm___boxed(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = lp_erdos867839_Erdos839Gen_Mm(x_1);
lean_dec_ref(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* lp_erdos867839_Erdos839Gen_qseq(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; uint8_t x_4; 
x_3 = lean_unsigned_to_nat(0u);
x_4 = lean_nat_dec_eq(x_2, x_3);
if (x_4 == 1)
{
lean_object* x_5; 
x_5 = lean_unsigned_to_nat(1u);
return x_5;
}
else
{
lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; lean_object* x_14; lean_object* x_15; lean_object* x_16; lean_object* x_17; 
x_6 = lean_unsigned_to_nat(1u);
x_7 = lean_nat_sub(x_2, x_6);
x_8 = lp_erdos867839_Erdos839Gen_Mm(x_1);
x_9 = lp_erdos867839_Erdos839Gen_qseq(x_1, x_7);
x_10 = lean_nat_mul(x_8, x_9);
lean_dec(x_9);
lean_dec(x_8);
x_11 = lean_nat_mul(x_10, x_10);
x_12 = lean_nat_add(x_10, x_11);
lean_dec(x_11);
x_13 = lean_nat_add(x_7, x_6);
lean_dec(x_7);
x_14 = lp_erdos867839_Erdos839Gen_Ebd(x_1, x_10);
lean_dec(x_10);
x_15 = lean_nat_mul(x_13, x_14);
lean_dec(x_14);
lean_dec(x_13);
x_16 = lean_nat_add(x_12, x_15);
lean_dec(x_15);
lean_dec(x_12);
x_17 = lean_nat_add(x_16, x_6);
lean_dec(x_16);
return x_17;
}
}
}
LEAN_EXPORT lean_object* lp_erdos867839_Erdos839Gen_qseq___boxed(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = lp_erdos867839_Erdos839Gen_qseq(x_1, x_2);
lean_dec(x_2);
lean_dec_ref(x_1);
return x_3;
}
}
LEAN_EXPORT lean_object* lp_erdos867839_Erdos839Gen_Wd(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; lean_object* x_4; lean_object* x_5; 
x_3 = lean_ctor_get(x_1, 5);
x_4 = lp_erdos867839_Erdos839Gen_qseq(x_1, x_2);
x_5 = lean_nat_mul(x_3, x_4);
lean_dec(x_4);
return x_5;
}
}
LEAN_EXPORT lean_object* lp_erdos867839_Erdos839Gen_Wd___boxed(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = lp_erdos867839_Erdos839Gen_Wd(x_1, x_2);
lean_dec(x_2);
lean_dec_ref(x_1);
return x_3;
}
}
LEAN_EXPORT lean_object* lp_erdos867839_Erdos839Gen_Nn(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; 
x_3 = lean_ctor_get(x_1, 0);
x_4 = lean_unsigned_to_nat(2u);
x_5 = lp_erdos867839_Erdos839Gen_Wd(x_1, x_2);
x_6 = lean_nat_mul(x_3, x_5);
lean_dec(x_5);
x_7 = lean_nat_mul(x_4, x_6);
lean_dec(x_6);
return x_7;
}
}
LEAN_EXPORT lean_object* lp_erdos867839_Erdos839Gen_Nn___boxed(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = lp_erdos867839_Erdos839Gen_Nn(x_1, x_2);
lean_dec(x_2);
lean_dec_ref(x_1);
return x_3;
}
}
LEAN_EXPORT lean_object* lp_erdos867839_Erdos839Gen_Pb(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; uint8_t x_4; 
x_3 = lean_unsigned_to_nat(0u);
x_4 = lean_nat_dec_eq(x_2, x_3);
if (x_4 == 1)
{
return x_3;
}
else
{
lean_object* x_5; lean_object* x_6; lean_object* x_7; 
x_5 = lean_unsigned_to_nat(1u);
x_6 = lean_nat_sub(x_2, x_5);
x_7 = lp_erdos867839_Erdos839Gen_Nn(x_1, x_6);
lean_dec(x_6);
return x_7;
}
}
}
LEAN_EXPORT lean_object* lp_erdos867839_Erdos839Gen_Pb___boxed(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = lp_erdos867839_Erdos839Gen_Pb(x_1, x_2);
lean_dec(x_2);
lean_dec_ref(x_1);
return x_3;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib(uint8_t builtin);
lean_object* initialize_erdos867839_Erdos_Proofs_P0839(uint8_t builtin);
lean_object* initialize_erdos867839_Erdos_Proofs_P0867Gen(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_erdos867839_Erdos_Proofs_P0839Gen(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_mathlib_Mathlib(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_erdos867839_Erdos_Proofs_P0839(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_erdos867839_Erdos_Proofs_P0867Gen(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
