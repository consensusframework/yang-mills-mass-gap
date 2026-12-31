# ADENDO 70-A-C1 — conferência documental do relatório da FITA 70-A

**Natureza:** adendo factual ao `RELATORIO_70-A-VIABILIDADE.md` (27.790 B, SHA-256 `743fb037b8780e79169b8c173b81aa4ad9c34dbc30541d2ca6d7ee6fa034467c`) e ao `STONE70A_evidence.zip` (365.276 B, `67665fb431a25e2f7b684be6b5d572fa06f658207603394dc19f85dc6b7219dd`), em resposta à leitura técnica `01_LEITURA.md` da coordenação (30/12/2026). Os originais **não foram modificados**; este adendo os acompanha. Instância construtora: Claude Code. Coordenação científica: GPT Astra / Can. Coordenação humana: Jucelha Carvalho.

## 0. Custódia desta conferência

| Item | Resultado |
|---|---|
| Transporte 70-L | SHA-256 `e67fb2cb9522d01a293095cd594ed3a32f03e3dd70ba94bfb5d995484e818856` (sem camada gzip), manifesto 19/19 |
| `originais/Fita70A.zip` | idêntico ao transporte A recebido (`a3f342f6…`) |
| `originais/RELATORIO_70-A-VIABILIDADE.md` e `originais/STONE70A_evidence.zip` | byte-idênticos aos meus congelados em `stone70/a/out/` |
| `controle/conferir70.py a` | `PASS transport + A 19/19 + evidence 124/124; types/axioms 182/182; 112 promoted, 70 external`, rc=0 |
| Transporte A reextraído à parte: `base.py`, `placas.py`, `log.py base_lake_build.log` | PASS / PASS / `PASS project 166/0; warning blocks 114; 1893 certificates match run 585`, todos rc=0 |
| Evidência A reextraída: manifesto 124/124; cópia do relatório idêntica ao avulso | OK |
| Quatro módulos finais lidos contra os logs da A | sem divergência de identidade, mérito ou alvo |

**Conclusão:** nenhuma divergência de identidade, mérito ou alvo. As ressalvas abaixo são documentais; ficam registradas e a construção L prossegue.

## 1. Ressalvas aceitas (com a fonte conferida)

1. **Axiomas em Frontier (§1 e §9 do relatório).** O §9 diz "14 declarações, trio de axiomas"; o correto, conforme `01_fontes/MATRIZ_DECLARACOES.tsv`, é **12 no trio e 2 só com `{propext, Quot.sound}`**: `word_translate` e `p_zero_add_e0`. A terceira lista reduzida do total (3) é `Tests.T8_plane_empty`. Total 179 + 3 = 182, 0 `sorryAx`. Todas as listas estão contidas no trio, de modo que a conclusão de §1 ("3 em `{propext, Quot.sound}`") está certa; só a frase de §9 era imprecisa.
2. **Coluna `inspection_line`.** Aponta a linha do `#check @`; o `#print axioms` está na linha seguinte (conferido no `W70_Integrator.lean`, 182/182). O de/para da L traz as duas colunas separadas.
3. **Contagem de T3 e T5 (§5).** O quadro do relatório diz "T3: 9 + 3 abbrevs" e "T5: 4 + 1 abbrev". A `MATRIZ_T1_T10.tsv` tem T3 = 9 teoremas + 2 abreviações (`Ts`, `PHs`) = 11 e T5 = 4 + `ωs` = 5; `ωs` só aparece em T5. O texto do quadro contou `ωs` duas vezes. Totais por grupo na matriz: 4/11/11/6/5/5/7/8/5/8 = 70; T2 usa 3 `def` + 1 `abbrev` auxiliares.
4. **Rótulo "rederiva".** As 35 linhas rotuladas *rederiva* são classificação do autor e não 35 provas independentes: por exemplo, `T1_norm_E` reusa `norm_j_sq` diretamente, `T10_unitary_opNorm` aplica `T4_opNorm_T`, `T3_T_eq_PH` especializa `T_eq_PH_of_q_zero`. O caso `T8_ε_zero_depth_zero` só calcula `ε` em `r = 0`; não prova falha do previsor. `T10_scalar_sq_pos` prova `≥ 0`, não `> 0`.
5. **C2 e as tentativas `hilbert1`/`hilbert2` (§7, §11).** C2 original falhou nas linhas 13 e 19 por argumento explícito de `Completion.isUniformInducing_coe` (um erro de protótipo da coordenação, como ela mesma registra). O relatório diz que "o mesmo reparo foi necessário no ensaio (tentativa hilbert2)": a grafia foi de fato trocada no meu fonte **entre** `hilbert1` e `hilbert2`, mas `hilbert1` não chegou a elaborar o módulo (erro de raiz do `lean -o`) e o único erro de `hilbert2` é o caminho de importação. O diagnóstico de C2 não se materializou em nenhuma tentativa registrada; a frase do §7 é imprecisa.
6. **`IsClosed` de caminhos (§11, hilbert3).** O `IsClosed : List Step → Prop` que sombreou o da topologia é `LatticeGauge.IsClosed`, de `LatticeGauge/WilsonLoop.lean:40`, não algo de S68. A escrita `_root_.IsClosed` resolveu.
7. **`T2Space (H …)`.** O estouro de heartbeats é diagnóstico de síntese de instâncias no ambiente testado, não falha da propriedade matemática (que vale, pois `H` é um espaço métrico). A alternativa "`inferInstanceAs`" sugerida em §8 é sugestão, **não** execução registrada.
8. **"Acréscimos" ao roteiro (§8.5).** `T_unique` (B1), `T_eq_PH_of_q_zero` (D2), `tendsto_J_hrV` (E1), `T_ne_PH_iff` (F1) e `norm_pow_T_sub_le_of_PH_eq` (F2) já estavam pedidos no `01_ROTEIRO_LEAN.md` da A; não são acréscimos. Auxiliares realmente novos: `J_sub`, `hrV_plane`, `inner_T_J`, `T_coe`, `UEL_apply`, `j_symm_apply`, `j_apply_symm`, entre outros lemas de passagem.
9. **Lista de API (§6).** Não é lista exata de dependências diretas: `V` pertence a S69 (`WilsonReflectedQuotient.lean:42`), não à "base"; `Tn_apply` não é chamada nominal em nenhuma prova final (conferido por `grep`). A independência da taxa `q` em `pow_T_eq_iff` segue de a prova usar só simetria; isso não deve ser lido como independência transitiva de todas as dependências do termo concreto que constrói `T`.
10. **Registros da A (§10).** Os `run.txt` trazem prefixos de 16 hexadecimais dos `.olean` e um único `cmp` (testes em ens3); os binários não foram entregues (por regra) e os quatro pares de hashes completos não estavam na evidência. `remote_end.txt` é um resumo final, não duas capturas completas (a captura inicial da A ficou só na mensagem). `controles_base_placas.log` não contém a comparação dos 4 ativos da PREP com `BASE69`, e o hash do manifesto pós-build não está em `controle_log_base.log` (ficou no terminal). Distinção pedida: **observação do construtor** (mensagens), **prova entregue** (arquivos da evidência) e **rechecagem atual** (feita agora, §2). Nenhum carimbo foi recriado.

## 2. Rechecagens atuais (30/12/2026, feitas nesta conferência, registradas em `00_custodia/` do pacote L)

- `olean_full_hashes_A.txt`: SHA-256 completos dos quatro `.olean` da A ainda em disco, primeira execução (`ens/`) e repetição limpa (`ens3/`): `W70_Hilbert` `dfc9c6a1b901054fb9dcaac118b4461d48abd692acbcff93978e302eae48d4da` (iguais), `W70_Plane` `5b08c5ccd7473acc433d7803c1b23def6741ca306d47946240f7155a31610129` (iguais), `W70_Tests` `3104e496ed9d0800794b72c072e59f409cbfa4d53ba98f14de3416b2a493be73` (iguais), `W70_Frontier` `55f63cd37fabdd43411d77ddcb06bb291072ae92ad917c57476a731426b1aaf6` (iguais). É rechecagem atual sobre binários sobreviventes, não autenticação da execução original.
- `base69_vs_prep.txt`: os quatro arquivos de `BASE69` do transporte A são byte-idênticos aos quatro ativos construídos na 69-RELEASE-PREP (ainda em disco) e aos digests da Release `zenodo-v69` lidos agora no remoto (`remote_start.txt`).
- `controles_A_reexec.log`: reexecução de `base.py`, `placas.py` e `log.py` sobre o transporte A reextraído em diretório próprio.

## 3. Sobre o escopo científico (§2 da leitura)

Concordo integralmente. Em particular: `E` é um nome novo por `def` e `j` é equivalência linear; não se assume norma prévia em `Hq`; `dist_ι_sq` dá a distância refletida; a norma de `T` é limitada por 1 no núcleo e a igualdade literal `‖T‖ = 1` está só no teste externo `T4_opNorm_T`; `PH_mem_range` dá uma inclusão e `PH_smul_ω` dá a volta; a estabilidade vale em `k = 0` e a caracterização dos fixos exige `k ≥ 1`; a densidade é do próprio `planeSet`; a leitura da diagonal é uma igualdade e a não nulidade é outra questão. `CovPos (μ := μ)` é `0 < cov` para a medida indicada, não quantifica `β`, não exige lei local por si só e não fornece testemunha; nada se segue sobre positividade de `T`, espectro, limite contínuo ou gap físico.

## 4. Política para L

Aceita: promover os três módulos integrais (112 nomes) com os comentários da proposta, que explicitam as distinções acima; os 70 nomes de `Tests` ficam externos, inclusive a especialização `U(n)`; o código declarativo é o da A (conferido: as cópias de `proposta/` diferem dos meus fontes apenas em docstrings de cabeçalho, três docstrings de teoremas, imports e os `#print axioms` anexados). A numeração pública fica para a DOC.
