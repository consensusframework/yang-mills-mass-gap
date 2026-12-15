# ADENDO 63-A-C1 — precisões documentais sobre o gate de viabilidade 63-A

**Data:** 2026-12-15. **Base:** `zenodo-v62` = F = `57893cf2d46ef7b8c58b569c0cdc87171638f3fa` (remoto só leitura, inalterado).
**Alcance:** revisão dos cinco pontos da FITA 63-A-C1 contra os registros do pacote `STONE63A_evidence.zip`
(193.029 B, SHA-256 `6c66c182f2a53d548bfd6a65a09f633371784d59cf7cdbecdaf8ccef1690570d`, manifesto 33/33 reconferido)
e contra uma execução nova de controle. Nenhum arquivo da 63-A, do J2 ou do adendo J2-C1 foi alterado; o relatório
`RELATORIO_63-A-VIABILIDADE.md` (11.058 B, `5fd11205…`) permanece o original. Os cinco pontos **confirmam-se**;
nenhum deles refuta os alvos T, P, C, U, D1–D4. Não há discordância a registrar.

## 1. Censo: 67 declarações explícitas, 66 inspecionadas no gate

- **Confirmado.** `src/T63A.lean` (tentativa 3 = fonte final, SHA-256 `6fd329f8790c6a498dfb13d18a263115a321890cf1b32f15473f17516b6e8f94`) contém **67** declarações explícitas: 54 `theorem`, 8 `noncomputable def`, 3 `def`, **2 `abbrev`** (`F`, linha 28; `τ`, linha 31).
- **Causa.** `src/gen_checks.py`, linha 12, captura nomes com a classe ASCII `[A-Za-z0-9_'.]+`; `τ` (U+03C4) não casa. Por isso `src/T63A_checks.lean` tem 66 `#check @` e 66 `#print axioms`, e o log `T63A_checks.log` traz 66 assinaturas e 66 inspeções — **corretas para os 66 nomes pedidos**. A 67ª saída não existe no log antigo e não lhe é atribuída.
- **Impacto.** `τ` foi elaborada e usada (em `c`, `F_translate_iterate`, `test_k_eq_M_return`), mas não teve inspeção individual no gate. O ponto 2 fecha a lacuna. C0 (118/118 sobre `T_J2_C1_118.lean`) é conjunto distinto e permanece válido.
- **Redação a corrigir no relatório da 63-A:** onde se lê “66 declarações explícitas … 66/66 assinaturas … 66/66 certificados”, leia-se “67 declarações explícitas; 66 pedidas e 66 obtidas no gate; a de `τ` obtida em C1”.

## 2. Controle completo: 67/67 em execução nova sobre F

- `controle/T63A_C1_checks.lean` (SHA-256 `012c92d50f4b1b69affb09ac975aeb7a6e26f270d08d1542a7f4d414052cd00f`) tem prefixo **byte-idêntico** a `src/T63A_checks.lean` (`50720dce…`), seguido apenas de um comentário, `#check @LatticeGauge.S63.τ` e `#print axioms LatticeGauge.S63.τ` (conferido por `cmp` do prefixo e diff das três linhas finais).
- `J2Body.lean` do pacote (SHA-256 `a27d87dc95afe67cfd8990491317ac3e4cf6149cd925b58135cbd16c6e9a64e4`; igual a `src/T_J2_ALL.lean` do J2 menos as 32 linhas `#print axioms`, conferido) recompilado em diretório privado sobre F: `lake env lean --root=<dir> -o J2Body.olean -i J2Body.ilean J2Body.lean`, **rc=0**, 3 min 03 s (`logs/J2Body_c1_build.log`, `.rc`). Olean `8d2e4731…`.
- Controle executado com esse diretório no `LEAN_PATH`: **rc=0**, 0 erros, 58,072 s (`logs/T63A_C1_checks.log`, SHA-256 `e6229a91…`; `.rc` separado).
- Leitor da coordenação: `python3 controle/ler_63.py c1 logs/T63A_C1_checks.log` → “c1 67 nomes, assinaturas e inspeções; τ: ['Quot.sound', 'propext']”. Modo `historico` sobre o log antigo → “66 …; τ: ausente no original”. Saídas em `logs/ler63_c1.txt` e `logs/ler63_historico.txt`.
- Mapa Unicode 67/67 e comparação nominal: as 66 assinaturas anteriores reaparecem **idênticas** no log novo (comparação textual por nome); a 67ª é `@LatticeGauge.S63.τ : {G : Type u_1} → {L : ℕ} → [NeZero L] → Config L G → Config L G`, certificado `[propext, Quot.sound]`.
- `J2Body` foi usado **somente** neste controle; os módulos da 63-L não o importam e nenhum `import J2Body` existe na árvore (grep). O caminho de importação privado foi liberado após o controle.

## 3. T6–T8: uso matemático versus assinatura efetiva

- **Confirmado.** O `include hβ mχ hχabs hsmall` de `src/T63A.lean` (linha 545) alcança todo o `section Tests`, inclusive T6–T8. O log de `#check` mostra, nos três tipos, `∀ {G} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] {β : ℝ}, 0 ≤ β → ∀ {χ}, Measurable χ → (∀ g, |χ g| ≤ 1) → β ≤ 1/40000 → …`; em T8 aparecem ainda `(μm) [SigmaFinite μm] [IsProbabilityMeasure μm]` e um **segundo** par `(β : ℝ) (χ : G → ℝ)`, explícito, ligado ao enunciado.
- **Distinção.** Matematicamente, T6 (`¬ (2·1+3+2 ≤ 6)`) e T7 (`¬ (2M ≤ M)` para `M > 0`) são aritméticos e não dependem de grupo, medida ou regime; T8 (`c_M(M) = c_M(0)`) depende só da periodicidade da v62 (`μm`, um par `β`, `χ`). As premissas extras na **assinatura efetiva** da matriz original são artefato do `include`; não enfraquecem o que foi provado, mas a matriz de testes da 63-A deve ser lida com essa ressalva.
- **Na 63-L** (arquivo externo `T63L_api_tests.lean`): T6 e T7 recompilados **sem qualquer parâmetro** de grupo ou análise (T6 prova também `2·3 = 6`); T8 apenas com `{G} [Group G] [MeasurableSpace G] (μm) (M) [NeZero M] (β) (χ)`, um único par, sem pequenez, majorante ou mensurabilidade. Os três tipos completos estão no log de testes do pacote da 63-L (`#check @LatticeGauge.T63L.test_R1_M6_k3_excluded`, `…test_k_eq_M_excluded`, `…test_k_eq_M_return`).

## 4. Redação: `R+k ≤ B`, `cinf`, `shiftAll`

- **`R+k ≤ B`.** A condição corrigida na tentativa 2 vale em `sqLoop_agree_B`, `H_agree` e `restricted_H_eq`, e também para `R = 0`. A docstring de `sqLoop_agree_B` ainda dizia `R+k+1 ≤ B`: corrigida nos módulos da 63-L para “(`R+1 ≤ B`, `R+k ≤ B`; valid also for `R = 0`)”. Não se confunde com `R+k+1 < M`, que é a hipótese de não-envolvimento dos lemas de transporte (`castSite_baseB`).
- **`cinf`.** A docstring dizia “defined for every k”; a definição recebe `hk : 1 ≤ k` e nada é definido em `k = 0`. Corrigida na 63-L para “defined for `k ≥ 1` (the hypothesis `hk` is an argument; nothing is defined at `k = 0`)”. O relatório da 63-A deve ser lido com essa precisão: o limite `c∞(k)` existe para `k ≥ 1`.
- **`shiftAll`.** Na tentativa 1 a ordem era `shift3^R (shift2^R (shift1^R (shift0^R x)))`; na final é `shift0^R (shift1^R (shift2^R (shift3^R x)))`, para casar com a ordem de reescrita de `transAll`. O auxiliar `shiftAll_shift2_origin` entrou na tentativa 2 para fechar `gibbs_H`. Ambos já constam da lista de correções do relatório; ficam aqui registrados como mudanças de **definição/enunciado auxiliar** entre tentativas, não só de prova.

## 5. Tempos e registros

- Logs das tentativas (`real`): **11,594 s / 20,882 s / 13,155 s**; log das inspeções: **49,080 s**. O relatório escreveu “cada tentativa 12–13 s” e “`checks` 15 s”: leia-se os valores acima. São dados históricos; não alteram resultado algum.
- O “rc=0” de cada execução da 63-A é informado pelo construtor no relatório, a partir dos logs. Nesta C1 cada execução nova tem seu `.rc` separado (`J2Body_c1_build.rc`, `T63A_C1_checks.rc`), ambos `rc=0`.

## Conclusão

C1 **fechou**: censo 67 explicado e completado (67/67 em execução nova sobre F), T6–T8 distinguidos e corrigidos na L,
docstrings e ordem de `shiftAll` registradas, tempos corrigidos. O caminho de importação privado de `J2Body` foi liberado
e não vaza para a árvore. Autorizada pela fita, a 63-L prosseguiu a partir de F.
