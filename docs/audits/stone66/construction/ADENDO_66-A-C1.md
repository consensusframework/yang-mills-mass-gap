# ADENDO 66-A-C1 — resposta aos cinco grupos da leitura da coordenação

Documental, fora da árvore. Os originais (`RELATORIO_66-A-VIABILIDADE.md`, `STONE66A_evidence.zip`, transporte da A) ficam inalterados; este adendo corrige e precisa o relato. Cada item: trecho, leitura literal, correção, impacto. Nenhum registro retroativo foi criado; nada foi reencenado.

## C1.1 — dependências e domínios (seção 3 do relatório)

| Afirmação da leitura | Conferência no original | Correção / precisão | Impacto |
|---|---|---|---|
| `converge`/`transfer` estão no Core da A e usam a 64/65 | `W66_Core.lean:339,347`: ambos são teoremas do ensaio (`Tendsto (Aseq …) atTop (𝓝 ∫ f dμ)` e a transferência de igualdade eventual), provados com `exists_box`, `tendsto_Aseq` e `integral_eq_ω` da v65 | Confirmado. O relatório (§3, item C) diz "usa `converge`/`transfer` da v65"; o correto é: **`converge`/`transfer` são do Core da A** e **apoiam-se** em `tendsto_Aseq`/`integral_eq_ω` da v64/v65 | Só redação; a cadeia A→F (`CADEIA_A_F_66A.txt`) já os lista em `W66_Core` |
| `isLocal_P` usa `s.filter (fun l => l ∉ Set.range e)` | `W66_Resample.lean:235-236`: `IsLocal (P μm e f) (s.filter fun l => l ∉ Set.range e) C` | Confirmado. O suporte `(s ∪ star ℓ).erase ℓ` que o relatório cita é o de **`isLocal_K`** (`W66_Core`), suficiente e não minimal; não é o tipo literal de `isLocal_P` | Nenhum no núcleo |
| `A_aW_mul_eq` exige também `2 ≤ L` | `W66_Core.lean`: `(hL2 : 2 ≤ L) {d : ℕ} (hL : 2 * d + 1 ≤ L) (ℓ) (hℓ : InBoxZ d ℓ) … (hs : ∀ l ∈ s, InBoxZ d l)` | Confirmado: `hL2` entra em `wilsonAction_update_sub` (incremento da ação), `hL` na identidade de janela `per_updF_eq`. São dois limiares distintos, para duas coisas distintas | O relatório §3 só menciona `2d+1 ≤ L`; precisar no cabeçalho L |
| `A_aΛ_mul_eq`: limiar `2(d+1)+1 ≤ L` | `W66_Block.lean:394-397`: `(hL : 2 * (d + 1) + 1 ≤ L) (he_inj) (he : ∀ i, InBoxZ d (e i)) (hf) (hs : ∀ l ∈ s, InBoxZ d l)`; `toTorus_injOn_FΛ` e `wilsonAction_updF_sub` usam o mesmo `2(d+1)+1` | Confirmado. O `+1` vem de `FΛ` alcançar bases `x − e_j` dos elos do bloco (`inBoxZ_sub_e`): para blocos o limiar é `2d+3`, não `2d+1`. A injetividade do bloco é hipótese explícita | Precisar no cabeçalho de `WilsonBlockLaw` |
| `integral_ker` não demonstra integrabilidade de função mensurável arbitrária | `W66_DLR.lean:74-76`: `(mf : Measurable f) : ∫ V, f V ∂(ker …) = KΛ … f U` | Confirmado: a igualdade é entre as duas integrais de Bochner **como estão definidas** (ambas valem 0 quando `f` não é integrável para a medida em causa; o núcleo é finito). O relatório §4 ("a identidade vale para toda `f` mensurável") é literalmente verdadeiro, mas não afirma, nem o ensaio prova, integrabilidade | Precisar no docstring de `integral_ker`; os usos (`ker_univ`, `ker_apply_eq`) são com indicadores/constantes, integráveis |

## C1.2 — interpretação (seção 6)

- Confirmado que o relatório não embala um `Gibbs` novo e que distingue (§6) a medida construída na v65 da propriedade DLR provada. Precisão a registrar: **são quatro coisas distintas** — (i) a medida `muInf`/`lam` já construída na v65; (ii) sua propriedade DLR (`measure_inter_eq_lintegral_ker`, para toda `μ` com `HasLocalLaw`); (iii) a consistência dos núcleos (`KΛ_KΛ_of_subset`, pontual, sem `HasLocalLaw`); (iv) a **ausência** de empacotamento adicional (não há `structure` de especificação nem identificação com `condExp`).
- "Invariância": o relatório usa a palavra em "sem DLR nem invariância circular" (§2) e em "`ratio` invariante sob `updF e`" (§3-F4). Correção: a única invariância **provada aqui** é a da medida pela reposição (`bind_ker_eq`). Translações são tratadas na v65, não aqui. **Não há** invariância de gauge geral nem unicidade entre soluções DLR: uma segunda solução DLR hipotética não vem munida de `HasLocalLaw`, e a unicidade de Gibbs permanece aberta. Sem conclusão sobre gap ou contínuo.

## C1.3 — alcance dos testes

- `T3_action_changes` (`W66_Tests.lean`): enuncia `∃ V V'`, acordo nos quatro elos da face remota `toTorus 4 ((2,2,2,2),0,1)` e `wilsonAction V ≠ wilsonAction V'`; o `12` é calculado **dentro da prova** (via `d_of_Bev_plus`) e não aparece no enunciado. `T3_far_change` é a igualdade geral de incrementos sob acordo na estrela. Confirmado que **não estavam reunidos no mesmo par explícito**; isso é o objeto de **P8** na L (controle novo, não resultado da A).
- `T10_nonlocal_event`: `μ Neg = ∫⁻ κ(U, Neg) dμ` para **todo** elo `ℓ` — testa `Neg` como evento global `B`. Confirmado que **não afirma** que `Neg` seja exterior a todo elo: `seqLink 0 = ((1,0,0,0),0)` pertence à sequência, logo `Neg` **não** é exterior ao elo `((1,0,0,0),0)`. `T10_exterior_event` é o teste separado com o cilindro exterior `B₊`. P6–P7 (exterioridade de `Neg` ao elo da origem `two 0` e identidade localizada) são controles novos da L.
- Simetria do vértice e S₃ em Lean: **não executados**, como o relatório registra.

## C1.4 — censo e logs

- `CENSO_66A.txt` linha 10 imprime "`#check = 325 #print axioms = 325`" porque conta a menção literal no comentário de cabeçalho do integrador. **Há 324 comandos reais de cada espécie** (`grep -c '^#check'` = 324 = `^#print axioms`), como a auditoria (`AXIOMS_AUDIT_*`) usa. Correção registrada; a tabela de inventário está certa.
- `06_controles_coordenacao/SUMMARY.txt` diz "`C2_Pato … checks=2 … axioms=4`". Conferido no log: **3 tipos impressos** (`@normalize`, `beta_zero` sem `@`, `@detect`) e **4 certificados**. O contador do resumo exigia `@` no início da linha; o `2` está errado, o `4` certo. C0/C1/C2 **não** compõem os 324.
- Integradores: o log `int1` tem 170.521 B e o limpo 170.484 B; a diferença é exatamente o rodapé do invólucro `rc=0 seconds=184 errors=0 warnings=0\n` (37 B). **A saída do Lean é idêntica**; os arquivos brutos **não** são idênticos. O relatório diz "saída idêntica" — correto se lido como saída do Lean; fica aqui precisado.
- `00_custodia/bench_lake_build_S.log`: **4 Built** e **98 Replayed explícitos** de `LatticeGauge` (os demais módulos do projeto não imprimem linha). Não se infere daí "136 Replayed" nem um rebuild integral de S; o log é de um `lake build` com cache reaproveitado. O rebuild **limpo da A** é dos **oito arquivos privados** (`03_recompilacao_limpa`), não do projeto. A nota de custódia da A diz "restantes Replayed" — precisar: 98 linhas explícitas.

## C1.5 — tentativas e registros

- São **74 diretórios** de tentativa, todos com fonte copiado e `out.log`; **67** têm `env.txt` individual. Faltam `env.txt` em `geo1–geo4` e `res1–res3` (as sete primeiras tentativas, antes de o driver passar a gravá-lo). O que está registrado em comum para todas: fonte exato, saída integral do Lean e a linha `rc=… seconds=… errors=… warnings=…`. Para as sete sem `env.txt`, a toolchain e o manifesto são os mesmos do restante da sessão (bench em S), mas **isso não está gravado por tentativa** e não se infere aqui como registro.
- As duas sondas (`probe_stmt`, `probe_A`, com `sorry`) estão segregadas em `08_sondas`, fora do censo.
- `pato66.py`: **foi executado** na Etapa Zero (`controles_python.log`: "OK: ambos os registros coincidem", rc=0), como o §5 do relatório diz. O §6 ("o controle Python da coordenação foi apenas lido") está **errado na redação**: o que não foi feito foi **S₃ em Lean**; o controle Python de S₃ incluído em `pato66.py` rodou e sua saída está guardada. Separação: Python (executado, rc=0) ≠ S₃ em Lean (não executado).
- Comparação de enunciados (§4 e `MUDANCAS_ENUNCIADO_66A.txt`): é **primeira cópia preservada × fonte final**, por arquivo. **Não** é comparação de cada par consecutivo de tentativas; mudanças intermediárias que tenham sido desfeitas antes do final não aparecem nessa lista (as cópias por tentativa permitem reconstituí-las, mas isso não foi feito).

## Veredito do adendo
Nenhuma divergência de mérito ou integridade: todos os pontos são de redação, contagem de resumo ou alcance de afirmação, e todos se confirmam nos originais. O núcleo (272 nomes, tipos e mapas) permanece como certificado. **Prossegue-se à construção.**
