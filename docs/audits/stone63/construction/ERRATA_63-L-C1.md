# ERRATA 63-L-C1 — correções documentais do construtor ao relatório 63-L e ao adendo 63-A-C1

**Data:** 2026-12-15 18:04 UTC (fuso UTC). **Natureza:** passagem exclusivamente documental do autor da 63-L, após a QA1
(PASS NO ESCOPO em C). Nenhuma alteração do candidato, dos originais, de Git, Lean, CI ou rede. Não escrevo em nome da QA1.

**Candidato:** C = `50dec45890f977c4d75d85f750292b76a330d63c`, pai único F = `57893cf2d46ef7b8c58b569c0cdc87171638f3fa` (zenodo-v62).
**Originais corrigidos por esta errata (preservados intactos):**
- `RELATORIO_63-L.md`, 9.495 B, SHA-256 `80c56ba403a6d2b21ec59bf4bc24fe1dc11e0ed98adfe614c6612303b9a12a84`;
- `ADENDO_63-A-C1.md`, 7.285 B, SHA-256 `9d55b76ab5e0214d491a53711a1b7c544c43203e4bae15d9dc79ef687708fd80`.

**Material conferido:** transporte `PEDRA63_PARA_FABLE_63-L-C1.zip` (1.461.522 B, SHA-256
`bfc9a8456eeac8d19551106b1b75a8494cbfbd260c364f1e1ed957fb79333c04`): CRC sem erros; `MANIFESTO_SHA256.txt` 11/11,
cobertura exata (todos os arquivos, sem auto-inclusão). Manifestos internos: 63-A 33/33, 63-L 66/66, QA1-63 63/63, QA1-62 53/53.
Os três avulsos da QA1 são byte-idênticos às cópias internas; o `ADENDO_63-A-C1.md` avulso é idêntico ao interno da L; os
dois originais acima e os ZIPs 63-A, 63-L e QA1-62 são idênticos aos que entreguei/recebi. Nenhuma discrepância.

## D-1 · Certificados: 678 / 509 é a contagem correta; 675 / 506 é erro de extração

- **Onde:** relatório 63-L §4 (texto) diz, corretamente, “678 saídas = 509 herdadas + 169 novas, 678 nomes distintos” e
  “509 mapas herdados idênticos”. Os derivados do pacote, porém, dizem outra coisa: `analysis/cert_map_clean.tsv` tem 675
  linhas; `analysis/warnings_and_certs_vs_QA1_62.txt` diz “certs new: 675, baseline: 506, old names present 506 of 506”.
- **Causa:** o leitor de `commands/analyze_warnings.py` (e o gerador do TSV) fecha o nome no **primeiro apóstrofo**
  (`'([^']+)'`). Três nomes herdados terminam em apóstrofo e ficaram de fora, nos dois logs igualmente:
  `LatticeGauge.activityRestrictedMarkedGas_eq_sum_core_mul_restricted'`, `LatticeGauge.ActivityProfileOptimalCover.budget_nonneg'`,
  `LatticeGauge.ActivityProfileOptimalGeometry.ofReach'` — os três com o trio `[propext, Classical.choice, Quot.sound]`.
- **O que a evidência permite afirmar (releitura do log bruto `logs/clean/build_full_clean.log`, apóstrofos, Unicode e
  saídas multilinha preservados):** 678 saídas, 678 nomes distintos, **0 duplicatas, 0 ausências, 0 extras, 0 axiomas fora do
  trio**; 10 nomes sem axioma (“does not depend on any axioms”); 509 herdados com conjuntos **iguais** aos do
  `QA1_62_evidence/build_full_clean.log` (509/509); 169 novos. Referências cruzadas: `MAPA_COORDENACAO_678.tsv`,
  `certs_full_build.tsv` e `builder_certs_recomputed.tsv` da QA1 têm, cada um, 678 nomes = os do log, conjuntos iguais em
  678/678, com os mesmos 10 vazios (“NO AXIOMS” nos mapas da QA1 e “[]” no da coordenação são o mesmo conjunto vazio, não
  falta de certidão). `ler63_limpo.txt` da coordenação já lia “509 herdados + 169 novos”.
- **Redação corrigida:** mantém-se o texto do relatório (678/509). Acrescente-se: “os derivados `cert_map_clean.tsv` e
  `warnings_and_certs_vs_QA1_62.txt` subcontam 3 nomes herdados com apóstrofo (675/506) por defeito do leitor; prevalece o
  log”. O TSV não é substituído; esta errata registra a proveniência do erro.
- **Efeito sobre o candidato:** nenhum.

## D-2 · Avisos: o que o script do construtor comprova

- **Onde:** relatório 63-L §4: “Avisos `LatticeGauge/`: 114 = 114, multiconjunto idêntico (ordenados, `cmp` igual)”.
- **O que o script faz de fato:** `analyze_warnings.py` extrai apenas a **linha de cabeçalho** de cada aviso
  (`arquivo:linha:coluna: mensagem`) e compara os multiconjuntos dessas linhas; `warnings_cmp.txt` compara as mesmas
  linhas ordenadas. Não compara os blocos integrais (linhas de continuação, lista de instâncias, notas do linter).
- **O que a evidência permite afirmar:** pelo método do construtor, 114 cabeçalhos no candidato e 114 na baseline, multiconjunto
  igual, 0 nos cinco módulos novos. A comparação de **blocos integrais** com multiplicidade (114 = 114 iguais, 0 novos, blocos
  de dependências separados e também iguais) é da QA1 (`warnings_block_comparison.txt`, `compare_warning_blocks.py`) e não
  deve ser atribuída ao script histórico. Os blocos de dependências (Mathlib) não entram no total de projeto em nenhum dos dois.
- **Redação corrigida:** “Avisos `LatticeGauge/`: 114 = 114 cabeçalhos, multiconjunto idêntico pelo comparador do construtor
  (cabeçalhos `arquivo:linha:coluna: mensagem`, ordenados, `cmp` igual); 0 nos cinco módulos. A igualdade dos blocos integrais
  foi estabelecida pela QA1.”
- **Efeito sobre o candidato:** nenhum.

## D-3 · Cronologia (adendo 63-A-C1, §4): o que mudou em que tentativa

- **Onde:** adendo §4 diz que a condição `R+k ≤ B` foi “corrigida na tentativa 2” e que `shiftAll_shift2_origin` “entrou na
  tentativa 2”; diz ainda que `R+k+1 < M` “é a hipótese de não-envolvimento dos lemas de transporte (`castSite_baseB`)”.
- **O que os fontes `logs/T63A_attempt{1,2,3}.lean.txt` de `STONE63A_evidence.zip` mostram (enunciados, não docstrings):**
  - `shiftAll`: ordem `shift3^R (shift2^R (shift1^R (shift0^R x)))` na tentativa 1; `shift0^R (shift1^R (shift2^R (shift3^R x)))`
    a partir da **2** (igual na 3). Correto no adendo.
  - `shiftAll_shift2_origin`: ausente nas tentativas 1 e 2; presente só na **3**.
  - `sqLoop_agree_B`, `H_agree`, `restricted_H_eq`: `hRkB : R + k + 1 ≤ B` nas tentativas 1 **e 2**; `R + k ≤ B` só na **3**.
  - `castSite_baseB`: `hRk : R + k < M` nas três tentativas e no candidato (linha 257 de `SquareCorrelationComparison.lean`).
    A hipótese mais forte `R + k + 1 < M` está em `sqSupport_cast_B` e `S_cast` (com `R + 1 < M`), nas três e no candidato
    (linhas 307 e 325). São coisas distintas: `R+k ≤ B` é **pertinência da segunda face à janela**; `R+k < M` e
    `R+k+1 < M` são **ausência de volta no cast** (do sítio-base e dos quatro sítios da face, respectivamente).
- **Redação corrigida (adendo §4):** “A ordem de `shiftAll` mudou na tentativa 2. O auxiliar `shiftAll_shift2_origin` e a
  condição `R+k ≤ B` em `sqLoop_agree_B`, `H_agree` e `restricted_H_eq` entraram na tentativa 3 (as tentativas 1 e 2
  traziam `R+k+1 ≤ B`). Não confundir com as hipóteses de cast: `castSite_baseB` recebe `R+k < M`; `sqSupport_cast_B` e
  `S_cast` recebem `R+k+1 < M` e `R+1 < M`.” O relatório da 63-A, ao listar os erros da tentativa 2 e suas correções, descreve
  as mudanças que **produziram** a tentativa 3; a redação do adendo as atribuiu à própria tentativa 2.
- **Efeito sobre o candidato:** nenhum (os enunciados do candidato são os da tentativa 3, conferidos no fonte).

## D-4 · Testes externos e atribuições (relatório 63-L, §4)

- **Onde:** relatório §4, parágrafos “Testes externos” e “Controles extras”.
- **O que a evidência permite afirmar (`tests/T63L_api_tests.lean`):** **23 teoremas e 2 definições** = 25 declarações de
  teste; 194 comandos `#check @` = 169 alvos do candidato + 25 do próprio arquivo; **18** `#print axioms` individuais. As 194
  assinaturas do extrato são assinaturas, **não** 194 certificados novos dos módulos (os certificados novos dos módulos são
  169, no log do rebuild). Os sete itens do arquivo sem impressão individual — `cubeLinks`, `faceA`, `control_touches_both`,
  `tau_is_translate_dir2`, `facePath_is_sqLoop`, `F_is_wilsonLoop_sqLoop`, `exp_sub_le` — foram inspecionados em cópia privada
  pela **QA1** (`tests/t8_private_copy_T63L_plus7.lean`), não pelo construtor.
- **Atribuições:** o construtor provou externamente (a) o limiar ε com `M₀ = 4R+3` independente de k **dentro da janela**
  `1 ≤ k`, `2k ≤ M` (`eps_threshold`) e (b) o caso **M = 59**, `1 ≤ k ≤ 29` (`M59_within_one_percent`, `M59_KE14`). A QA1 fez
  prova própria e **estendeu** para todo `M ≥ 59`, `1 ≤ k`, `2k ≤ M`, inclusive entre dois volumes finitos `M ≤ N`
  (`T6_uniform`, `T6_M59`). A cota `< 1/100` é **erro absoluto** `|c_M(k) − c∞(k)|`, não percentual relativo, e não é medida
  da correlação. Nada disso é incorporado ao candidato: são testes externos sobre a API publicada.
- **Redação corrigida:** no §4, após “17,7 s. Conteúdo: …”, ler “25 declarações (23 teoremas, 2 definições), 18 com
  `#print axioms` individual; os 7 restantes inspecionados pela QA1 em cópia privada”; em “Controles extras”, acrescentar
  “erro absoluto” em (b) e a nota de que a extensão a todo M ≥ 59 é da QA1.
- **Efeito sobre o candidato:** nenhum. Nenhum achado obriga a mudar teoremas, nem autoriza inferir estado de Gibbs infinito,
  unicidade de estado ou mass gap.

## Conclusão

Os quatro pontos **confirmam-se**; nenhuma divergência de mérito. As imprecisões são de registro (leitor com apóstrofo,
descrição do método de comparação de avisos, cronologia entre tentativas, contagens e atribuições dos testes). Candidato C,
originais e pacotes permanecem intactos. Esta errata é separada do `ADENDO_63-A-C1.md` e não o substitui.

HARD STOP: sem alteração do candidato ou dos originais, commit, push, PR, 63-P, publicação ou Pedra 64.
