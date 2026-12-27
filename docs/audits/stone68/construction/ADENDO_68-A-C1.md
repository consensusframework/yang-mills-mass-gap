# ADENDO 68-A-C1 — precisões documentais sobre a evidência da FITA 68-A

**Construtor:** Claude Code (instância construtora) · **Objeto:** `STONE68A_evidence.zip` (534.054 B, SHA-256 `e9c07a05434757ee7cad48777895bbd75bdc751d277887291907addb5d076602`) e `RELATORIO_68-A-VIABILIDADE.md` (13.152 B, `678b0ceb89298d6ac5ba9c681159a94388c0d94b170e643e7ea986c5281cd448`), ambos congelados e **não regravados**. · **Data:** 2026-12-22.

Este adendo responde, com evidência, aos cinco grupos da `01_LEITURA_DA_COORDENACAO.md`. Nada do pacote da A foi editado; os registros novos citados aqui vão à parte, em `STONE68L_evidence/00_custodia/registros_A_complementares/`, cada um com sua procedência declarada. Conferência prévia: `conferir68.py base` e `conferir68.py a ZIP_A` passaram (rc=0; 15/15, 3/3, 181/181, 99/99, relatório avulso idêntico à cópia interna, QA1-67 113/113).

## 1. B3 → B4

- Confirmado. A única diferença entre a fonte `W68_Transport.lean` da tentativa B3 e a fonte final (B4) é a inserção de `omit [Fintype ι] in` na linha 85; a partir de `Jequiv_apply` toda declaração desce uma linha (o conferidor da coordenação reproduz exatamente esse delta: "B4: 8 posições +1").
- Consequência no tipo: o `#check @Jequiv_apply` do integrador limpo **não traz mais** `[inst_1 : Fintype ι]`; os demais argumentos foram renumerados. A igualdade provada (`Jequiv b g = J b g`) e a prova (`rfl`) são idênticas. É, portanto, uma generalização do enunciado (uma hipótese de instância a menos), não mudança de prosa. Axiomas idênticos nos 351 nomes; tipos idênticos em 350; o único nome com tipo diferente é `Jequiv_apply`.
- As quatro tabelas `INVENTORY.tsv`, `MATRIZ_DECLARACOES.tsv`, `CLEAN_AXIOMS.tsv` e `INT2_AXIOMS.tsv` registram as oito linhas de B3 (85, 90, 101, 106, 117, 122, 133, 138) para `Jequiv_apply … KΛ_reflect_fun`, porque o inventário foi gerado antes da edição B4 e não foi regenerado. Isso é correto para `int2` (que compilou a fonte B3) e defasado de +1 para a recompilação final. O de/para está em `controle/LINHAS_B4.tsv` da fita L; a matriz A→L da 68-L traz a coluna "linha_A_final (B4)" já corrigida, sem substituir os originais.
- O primeiro integrador (`int1`) falhou por um nome espúrio `of`, capturado pelo gerador numa linha do comentário de cabeçalho de `W68_Unitary.lean` que começa por "instance of the base"; não era declaração Lean. O gerador foi corrigido para ignorar blocos de comentário e `int2`/limpo cobrem 351/351. A linha de comentário é removida na promoção, como pede a fita.

## 2. Censo e tentativas

- 351 = 275 (núcleo, oito arquivos) + 76 (testes). Núcleo: 236 `theorem`, 20 `def`, 16 `noncomputable def`, 3 `instance` (`Foto.instIsInvInvariantSignLaw`, `Unitary.instPolishSpaceMatrix`, `Unitary.instPolishSpaceUG`). Testes: 68 `theorem`, 7 `def`, 1 `noncomputable def` (`Uneg`), 0 instâncias. Os quatro `example` de U(n) não entram no censo. Os três lemas `IsLocal.sub'`, `IsLocal.neg'`, `IsLocal.sq'` vivem em `LatticeGauge.LocalLimit.IsLocal` (declarados com `_root_` em `W68_Seam.lean`) e **contam** entre os 275 do núcleo (estão no inventário com nome completo).
- Linhas: 1.838 LF nos oito arquivos, 415 nos testes, 715 no integrador (total 2.968; 2.253 sem o integrador, como o conferidor recomputou).
- Tentativas: 33 diretórios em `02_tentativas/`, 17 com rc=0 e 16 com rc=1 (A1–A5, B1–B4, C1–C3, D1–D3, E1–E4, F1–F2, S1–S3, T1–T3, U1–U4, int1–int2). Cada um é uma compilação de **um** arquivo. Distinguir de: (a) os dez arquivos da recompilação limpa final (`03_recompilacao_limpa/`, um log por arquivo); (b) as cinco sondas C0–C4 (`08_sondas/`).
- `clean_run1`: a primeira recompilação limpa da cadeia inteira (concluída 18:50:46Z, antes do `omit` em `Jequiv_apply`) **tem registros próprios recuperáveis**: `ENV.txt`, `SUMMARY.txt` e dez logs. Ela não foi incluída no pacote da A (só mencionada no relatório). Vai agora à parte, em `registros_A_complementares/clean_run1/`, com a procedência "diretório `w/clean_run1` da bancada da A, renomeado antes da recompilação final; anexado na L". Seu resultado: 10/10 rc=0, 0 erros, 1 aviso (`Jequiv_apply`, variável de seção `[Fintype ι]` não usada). B4 é, de fato, só a compilação de `W68_Transport.lean` com o `omit`; a cadeia inteira foi recompilada depois (`03_recompilacao_limpa/`).
- ZIP da A: 182 arquivos, 48 subdiretórios, mais a entrada de diretório da raiz: 231 entradas. Confirmado.

## 3. Bancada

- Log S67 (`bench_lake_build_S67.log`): 152 `Built LatticeGauge.*` distintos, 0 `Replayed LatticeGauge.*`, 1.332 `Replayed Mathlib.*`. 4.713 inícios de aviso: 114 do projeto (48 módulos antigos) e 4.599 externos (Mathlib/dependências). O conferidor da coordenação confirmou que os 114 blocos e o mapa das 1.509 certidões coincidem com o log `build_full_clean.log` da QA1-67.
- `bench_setup.txt` registra a comparação das nove revisões e a identidade do manifesto, mas não listou os nove HEADs nem os 400 resultados individuais. Não há registro bruto daquele instante além das linhas de `bench_setup.txt`. O que existe e vai à parte, **com procedência "observação feita durante a 68-L"**: `cache_heads_observed.txt` (os nove HEADs da cache de dependências lidos agora por `git rev-parse` em cada pacote, iguais aos nove pins de `lake-manifest.json`) e `bench_400_files_observed.tsv` (os 400 arquivos do snapshot da bancada, SHA-256 e bytes, conferidos agora contra `MANIFEST_v67.txt`: 400/400). Distinção explícita: a verificação da **cópia publicada** (ZIP v67, manifesto, QA1-67) foi reproduzida pela coordenação; a **observação da bancada** do construtor é esta, posterior. Nas evidências novas, os caminhos de ambiente foram reduzidos ao necessário (registrados uma vez em `ENV`/custódia).

## 4. Testes

- C0–C4 foram executadas pelo construtor, sem modificação, contra S67: 134 consultas `#check @` em C0; 6/5/7/6 nomes em C1–C4; dois avisos de estilo em C3 (`tac1 <;> tac2`), nenhum erro. Confirmado pelo conferidor (134/6/5/7/6).
- T5: os cinco casos nomeados exercitam a estimativa C (`T5_r_zero`, `T5_empty_support`, `T5_C_zero`, `T5_beta_zero`, `T5_beta_edge`); as aplicações de E2 nomeadas são `T5_E2_r_zero` e `T5_E2_beta_zero` (r = 0 e β = 0 com r ≥ 1). Os casos E2 de suporte vazio, C = 0 e β = 1/40000 estão cobertos pelo teorema geral `risk_hr_sub_L_le` e são exercitados explicitamente pelas pontes P2–P4 da 68-L.
- T2: testemunha não comutativa em Lean (`T2_noncomm_witness`, S₃ = `Equiv.Perm (Fin 3)`, por `decide`) e enumeração 1.296/648 em Python (`espelho68.py`).
- Duas extensões não executadas em Lean: o controle ℤ/3 com base assimétrica (B = −1) de T10 e o bloco com interação (três elos paralelos, exterior fixo em +1). Neste último o Python dá cov = 0 em u = 1 e **1/7000000000 < cov < 1/6000000000** em u = 40000/40001; esse sinal é do bloco finito com exterior fixo e não se transpõe à lei infinita.
- Os caminhos curtos da `MATRIZ_T1_T10.tsv` (`clean/logs/...`, `06_controles/...`) remetem a `03_recompilacao_limpa/logs/` e `06_controles_coordenacao/` do ZIP.

## 5. Hipóteses

- Em T3, `T3_single`/`T3_two` usam `KΛ_reflect` (exige `[IsInvInvariant]`, `hc`, `hi`, `[MeasurableInv]`, `[SigmaFinite]`), enquanto `T3_single_one`/`T3_two_one` usam `KΛ_one` (exige `Regime`). São hipóteses distintas e os `omit` dos testes refletem isso.
- `Regime` não fornece nenhuma das três simetrias; elas entram sempre como hipóteses explícitas (instância e dois argumentos).
- `HasLocalLaw` entra em D1 e, por aplicação direta, também em: a costura residual de E2 (`B_residual_eq`, duas aplicações de `integral_mul_eq_integral_mul_KΛ`), a cota superior de F2 (`cov_le`, via `S67.cov_le_of_abs`) e os momentos de um elo da fotografia (`integral_mul_R_eq_zero`, via `integral_mul_eq_integral_mul_K`).
- Em F2, `cov_le` não exige `Pos s` nem as três simetrias (só `Regime`, `HasLocalLaw`, localidade e separação); a conjunção `cov_two_sided` exige-as por causa da cota inferior.
- `B(F,g) = 0` (`Foto.B_F_eq_zero`, `T8_F1_applied`) quantifica sobre `g` admissível: `IsLocal g t D` com `Pos t`, não sobre funções arbitrárias.
- No opcional unitário, a lei concreta `μU = muInf (haarU n)` é a instância escolhida; não é hipótese adicional dos teoremas gerais, que recebem `Hμ : HasLocalLaw` para qualquer `μ`.

## Conclusão
Nenhuma falha de mérito ou identidade; as delimitações são históricas (linhas B3 nas tabelas, registros de bancada não listados) e ficam verificáveis com os anexos à parte. Prossegue-se à construção local da 68-L.
