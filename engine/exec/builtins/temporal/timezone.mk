// Why: Temporal needs case-insensitive IANA time zone lookup, offset parsing, and transition evaluation across full i64 epoch seconds.
//
// What: TimeZoneInfo, TzNameText/lookup helpers, OffsetBehavior, OffsetMatchBehavior, and GetNamedTimeZone* / InterpretISODateTimeOffset / GetStartOfDay functions.
//
// How: Binary-searches the 598 sorted std.time.tzdata zone names and parses TZif v2+ bytes directly from std.time.tzdata.Database over full i64 seconds with POSIX TZ footer evaluation (std.time.Zone.OffsetAt is unexported and std.time.Time spans only 1677-2262).

import oct_base.num
import std.time.tzdata

/// Parsed Temporal time zone identifier: either an IANA named zone (`name_idx` into `TzNameText`) or a fixed UTC offset in nanoseconds.
export struct TimeZoneInfo {
    /// `true` for a fixed offset zone (`+HH:MM` / `-HH:MM`), `false` for a named IANA zone (`"UTC"`, `"Europe/Berlin"`, ...).
    export is_offset: bool
    /// Index into `TzNameText` (`0..TzNameCount-1`) when `!is_offset`.
    export name_idx: u16
    /// Fixed UTC offset in nanoseconds (valid when `is_offset`, multiple of `NsPerMinute`).
    export offset_ns: i64
}

const UtcTzIndex: u16 = 594

/// All 598 IANA zone names of `std.time.tzdata` 2026c sorted in ASCII-lowercase order for case-insensitive O(log n) lookup.
const TzNameCount: int = 598
const TzNameText: str = "Africa/AbidjanAfrica/AccraAfrica/Addis_AbabaAfrica/AlgiersAfrica/AsmaraAfrica/AsmeraAfrica/BamakoAfrica/BanguiAfrica/BanjulAfrica/BissauAfrica/BlantyreAfrica/BrazzavilleAfrica/BujumburaAfrica/CairoAfrica/CasablancaAfrica/CeutaAfrica/ConakryAfrica/DakarAfrica/Dar_es_SalaamAfrica/DjiboutiAfrica/DoualaAfrica/El_AaiunAfrica/FreetownAfrica/GaboroneAfrica/HarareAfrica/JohannesburgAfrica/JubaAfrica/KampalaAfrica/KhartoumAfrica/KigaliAfrica/KinshasaAfrica/LagosAfrica/LibrevilleAfrica/LomeAfrica/LuandaAfrica/LubumbashiAfrica/LusakaAfrica/MalaboAfrica/MaputoAfrica/MaseruAfrica/MbabaneAfrica/MogadishuAfrica/MonroviaAfrica/NairobiAfrica/NdjamenaAfrica/NiameyAfrica/NouakchottAfrica/OuagadougouAfrica/Porto-NovoAfrica/Sao_TomeAfrica/TimbuktuAfrica/TripoliAfrica/TunisAfrica/WindhoekAmerica/AdakAmerica/AnchorageAmerica/AnguillaAmerica/AntiguaAmerica/AraguainaAmerica/Argentina/Buenos_AiresAmerica/Argentina/CatamarcaAmerica/Argentina/ComodRivadaviaAmerica/Argentina/CordobaAmerica/Argentina/JujuyAmerica/Argentina/La_RiojaAmerica/Argentina/MendozaAmerica/Argentina/Rio_GallegosAmerica/Argentina/SaltaAmerica/Argentina/San_JuanAmerica/Argentina/San_LuisAmerica/Argentina/TucumanAmerica/Argentina/UshuaiaAmerica/ArubaAmerica/AsuncionAmerica/AtikokanAmerica/AtkaAmerica/BahiaAmerica/Bahia_BanderasAmerica/BarbadosAmerica/BelemAmerica/BelizeAmerica/Blanc-SablonAmerica/Boa_VistaAmerica/BogotaAmerica/BoiseAmerica/Buenos_AiresAmerica/Cambridge_BayAmerica/Campo_GrandeAmerica/CancunAmerica/CaracasAmerica/CatamarcaAmerica/CayenneAmerica/CaymanAmerica/ChicagoAmerica/ChihuahuaAmerica/Ciudad_JuarezAmerica/Coral_HarbourAmerica/CordobaAmerica/Costa_RicaAmerica/CoyhaiqueAmerica/CrestonAmerica/CuiabaAmerica/CuracaoAmerica/DanmarkshavnAmerica/DawsonAmerica/Dawson_CreekAmerica/DenverAmerica/DetroitAmerica/DominicaAmerica/EdmontonAmerica/EirunepeAmerica/El_SalvadorAmerica/EnsenadaAmerica/Fort_NelsonAmerica/Fort_WayneAmerica/FortalezaAmerica/Glace_BayAmerica/GodthabAmerica/Goose_BayAmerica/Grand_TurkAmerica/GrenadaAmerica/GuadeloupeAmerica/GuatemalaAmerica/GuayaquilAmerica/GuyanaAmerica/HalifaxAmerica/HavanaAmerica/HermosilloAmerica/Indiana/IndianapolisAmerica/Indiana/KnoxAmerica/Indiana/MarengoAmerica/Indiana/PetersburgAmerica/Indiana/Tell_CityAmerica/Indiana/VevayAmerica/Indiana/VincennesAmerica/Indiana/WinamacAmerica/IndianapolisAmerica/InuvikAmerica/IqaluitAmerica/JamaicaAmerica/JujuyAmerica/JuneauAmerica/Kentucky/LouisvilleAmerica/Kentucky/MonticelloAmerica/Knox_INAmerica/KralendijkAmerica/La_PazAmerica/LimaAmerica/Los_AngelesAmerica/LouisvilleAmerica/Lower_PrincesAmerica/MaceioAmerica/ManaguaAmerica/ManausAmerica/MarigotAmerica/MartiniqueAmerica/MatamorosAmerica/MazatlanAmerica/MendozaAmerica/MenomineeAmerica/MeridaAmerica/MetlakatlaAmerica/Mexico_CityAmerica/MiquelonAmerica/MonctonAmerica/MonterreyAmerica/MontevideoAmerica/MontrealAmerica/MontserratAmerica/NassauAmerica/New_YorkAmerica/NipigonAmerica/NomeAmerica/NoronhaAmerica/North_Dakota/BeulahAmerica/North_Dakota/CenterAmerica/North_Dakota/New_SalemAmerica/NuukAmerica/OjinagaAmerica/PanamaAmerica/PangnirtungAmerica/ParamariboAmerica/PhoenixAmerica/Port-au-PrinceAmerica/Port_of_SpainAmerica/Porto_AcreAmerica/Porto_VelhoAmerica/Puerto_RicoAmerica/Punta_ArenasAmerica/Rainy_RiverAmerica/Rankin_InletAmerica/RecifeAmerica/ReginaAmerica/ResoluteAmerica/Rio_BrancoAmerica/RosarioAmerica/Santa_IsabelAmerica/SantaremAmerica/SantiagoAmerica/Santo_DomingoAmerica/Sao_PauloAmerica/ScoresbysundAmerica/ShiprockAmerica/SitkaAmerica/St_BarthelemyAmerica/St_JohnsAmerica/St_KittsAmerica/St_LuciaAmerica/St_ThomasAmerica/St_VincentAmerica/Swift_CurrentAmerica/TegucigalpaAmerica/ThuleAmerica/Thunder_BayAmerica/TijuanaAmerica/TorontoAmerica/TortolaAmerica/VancouverAmerica/VirginAmerica/WhitehorseAmerica/WinnipegAmerica/YakutatAmerica/YellowknifeAntarctica/CaseyAntarctica/DavisAntarctica/DumontDUrvilleAntarctica/MacquarieAntarctica/MawsonAntarctica/McMurdoAntarctica/PalmerAntarctica/RotheraAntarctica/South_PoleAntarctica/SyowaAntarctica/TrollAntarctica/VostokArctic/LongyearbyenAsia/AdenAsia/AlmatyAsia/AmmanAsia/AnadyrAsia/AqtauAsia/AqtobeAsia/AshgabatAsia/AshkhabadAsia/AtyrauAsia/BaghdadAsia/BahrainAsia/BakuAsia/BangkokAsia/BarnaulAsia/BeirutAsia/BishkekAsia/BruneiAsia/CalcuttaAsia/ChitaAsia/ChoibalsanAsia/ChongqingAsia/ChungkingAsia/ColomboAsia/DaccaAsia/DamascusAsia/DhakaAsia/DiliAsia/DubaiAsia/DushanbeAsia/FamagustaAsia/GazaAsia/HarbinAsia/HebronAsia/Ho_Chi_MinhAsia/Hong_KongAsia/HovdAsia/IrkutskAsia/IstanbulAsia/JakartaAsia/JayapuraAsia/JerusalemAsia/KabulAsia/KamchatkaAsia/KarachiAsia/KashgarAsia/KathmanduAsia/KatmanduAsia/KhandygaAsia/KolkataAsia/KrasnoyarskAsia/Kuala_LumpurAsia/KuchingAsia/KuwaitAsia/MacaoAsia/MacauAsia/MagadanAsia/MakassarAsia/ManilaAsia/MuscatAsia/NicosiaAsia/NovokuznetskAsia/NovosibirskAsia/OmskAsia/OralAsia/Phnom_PenhAsia/PontianakAsia/PyongyangAsia/QatarAsia/QostanayAsia/QyzylordaAsia/RangoonAsia/RiyadhAsia/SaigonAsia/SakhalinAsia/SamarkandAsia/SeoulAsia/ShanghaiAsia/SingaporeAsia/SrednekolymskAsia/TaipeiAsia/TashkentAsia/TbilisiAsia/TehranAsia/Tel_AvivAsia/ThimbuAsia/ThimphuAsia/TokyoAsia/TomskAsia/Ujung_PandangAsia/UlaanbaatarAsia/Ulan_BatorAsia/UrumqiAsia/Ust-NeraAsia/VientianeAsia/VladivostokAsia/YakutskAsia/YangonAsia/YekaterinburgAsia/YerevanAtlantic/AzoresAtlantic/BermudaAtlantic/CanaryAtlantic/Cape_VerdeAtlantic/FaeroeAtlantic/FaroeAtlantic/Jan_MayenAtlantic/MadeiraAtlantic/ReykjavikAtlantic/South_GeorgiaAtlantic/St_HelenaAtlantic/StanleyAustralia/ACTAustralia/AdelaideAustralia/BrisbaneAustralia/Broken_HillAustralia/CanberraAustralia/CurrieAustralia/DarwinAustralia/EuclaAustralia/HobartAustralia/LHIAustralia/LindemanAustralia/Lord_HoweAustralia/MelbourneAustralia/NorthAustralia/NSWAustralia/PerthAustralia/QueenslandAustralia/SouthAustralia/SydneyAustralia/TasmaniaAustralia/VictoriaAustralia/WestAustralia/YancowinnaBrazil/AcreBrazil/DeNoronhaBrazil/EastBrazil/WestCanada/AtlanticCanada/CentralCanada/EasternCanada/MountainCanada/NewfoundlandCanada/PacificCanada/SaskatchewanCanada/YukonCETChile/ContinentalChile/EasterIslandCST6CDTCubaEETEgyptEireESTEST5EDTEtc/GMTEtc/GMT+0Etc/GMT+1Etc/GMT+10Etc/GMT+11Etc/GMT+12Etc/GMT+2Etc/GMT+3Etc/GMT+4Etc/GMT+5Etc/GMT+6Etc/GMT+7Etc/GMT+8Etc/GMT+9Etc/GMT-0Etc/GMT-1Etc/GMT-10Etc/GMT-11Etc/GMT-12Etc/GMT-13Etc/GMT-14Etc/GMT-2Etc/GMT-3Etc/GMT-4Etc/GMT-5Etc/GMT-6Etc/GMT-7Etc/GMT-8Etc/GMT-9Etc/GMT0Etc/GreenwichEtc/UCTEtc/UniversalEtc/UTCEtc/ZuluEurope/AmsterdamEurope/AndorraEurope/AstrakhanEurope/AthensEurope/BelfastEurope/BelgradeEurope/BerlinEurope/BratislavaEurope/BrusselsEurope/BucharestEurope/BudapestEurope/BusingenEurope/ChisinauEurope/CopenhagenEurope/DublinEurope/GibraltarEurope/GuernseyEurope/HelsinkiEurope/Isle_of_ManEurope/IstanbulEurope/JerseyEurope/KaliningradEurope/KievEurope/KirovEurope/KyivEurope/LisbonEurope/LjubljanaEurope/LondonEurope/LuxembourgEurope/MadridEurope/MaltaEurope/MariehamnEurope/MinskEurope/MonacoEurope/MoscowEurope/NicosiaEurope/OsloEurope/ParisEurope/PodgoricaEurope/PragueEurope/RigaEurope/RomeEurope/SamaraEurope/San_MarinoEurope/SarajevoEurope/SaratovEurope/SimferopolEurope/SkopjeEurope/SofiaEurope/StockholmEurope/TallinnEurope/TiraneEurope/TiraspolEurope/UlyanovskEurope/UzhgorodEurope/VaduzEurope/VaticanEurope/ViennaEurope/VilniusEurope/VolgogradEurope/WarsawEurope/ZagrebEurope/ZaporozhyeEurope/ZurichFactoryGBGB-EireGMTGMT+0GMT-0GMT0GreenwichHongkongHSTIcelandIndian/AntananarivoIndian/ChagosIndian/ChristmasIndian/CocosIndian/ComoroIndian/KerguelenIndian/MaheIndian/MaldivesIndian/MauritiusIndian/MayotteIndian/ReunionIranIsraelJamaicaJapanKwajaleinLibyaMETMexico/BajaNorteMexico/BajaSurMexico/GeneralMSTMST7MDTNavajoNZNZ-CHATPacific/ApiaPacific/AucklandPacific/BougainvillePacific/ChathamPacific/ChuukPacific/EasterPacific/EfatePacific/EnderburyPacific/FakaofoPacific/FijiPacific/FunafutiPacific/GalapagosPacific/GambierPacific/GuadalcanalPacific/GuamPacific/HonoluluPacific/JohnstonPacific/KantonPacific/KiritimatiPacific/KosraePacific/KwajaleinPacific/MajuroPacific/MarquesasPacific/MidwayPacific/NauruPacific/NiuePacific/NorfolkPacific/NoumeaPacific/Pago_PagoPacific/PalauPacific/PitcairnPacific/PohnpeiPacific/PonapePacific/Port_MoresbyPacific/RarotongaPacific/SaipanPacific/SamoaPacific/TahitiPacific/TarawaPacific/TongatapuPacific/TrukPacific/WakePacific/WallisPacific/YapPolandPortugalPRCPST8PDTROCROKSingaporeTurkeyUCTUniversalUS/AlaskaUS/AleutianUS/ArizonaUS/CentralUS/East-IndianaUS/EasternUS/HawaiiUS/Indiana-StarkeUS/MichiganUS/MountainUS/PacificUS/SamoaUTCW-SUWETZulu"
const TzNameEnd: [598]u16 = [
    14, 26, 44, 58, 71, 84, 97, 110, 123, 136, 151, 169, 185, 197, 214, 226,
    240, 252, 272, 287, 300, 315, 330, 345, 358, 377, 388, 402, 417, 430, 445, 457,
    474, 485, 498, 515, 528, 541, 554, 567, 581, 597, 612, 626, 641, 654, 671, 689,
    706, 721, 736, 750, 762, 777, 789, 806, 822, 837, 854, 884, 911, 943, 968, 991,
    1017, 1042, 1072, 1095, 1121, 1147, 1172, 1197, 1210, 1226, 1242, 1254, 1267, 1289, 1305, 1318,
    1332, 1352, 1369, 1383, 1396, 1416, 1437, 1457, 1471, 1486, 1503, 1518, 1532, 1547, 1564, 1585,
    1606, 1621, 1639, 1656, 1671, 1685, 1700, 1720, 1734, 1754, 1768, 1783, 1799, 1815, 1831, 1850,
    1866, 1885, 1903, 1920, 1937, 1952, 1969, 1987, 2002, 2020, 2037, 2054, 2068, 2083, 2097, 2115,
    2143, 2163, 2186, 2212, 2237, 2258, 2283, 2306, 2326, 2340, 2355, 2370, 2383, 2397, 2424, 2451,
    2466, 2484, 2498, 2510, 2529, 2547, 2568, 2582, 2597, 2611, 2626, 2644, 2661, 2677, 2692, 2709,
    2723, 2741, 2760, 2776, 2791, 2808, 2826, 2842, 2860, 2874, 2890, 2905, 2917, 2932, 2959, 2986,
    3016, 3028, 3043, 3057, 3076, 3094, 3109, 3131, 3152, 3170, 3189, 3208, 3228, 3247, 3267, 3281,
    3295, 3311, 3329, 3344, 3364, 3380, 3396, 3417, 3434, 3454, 3470, 3483, 3504, 3520, 3536, 3552,
    3569, 3587, 3608, 3627, 3640, 3659, 3674, 3689, 3704, 3721, 3735, 3753, 3769, 3784, 3803, 3819,
    3835, 3860, 3880, 3897, 3915, 3932, 3950, 3971, 3987, 4003, 4020, 4039, 4048, 4059, 4069, 4080,
    4090, 4101, 4114, 4128, 4139, 4151, 4163, 4172, 4184, 4196, 4207, 4219, 4230, 4243, 4253, 4268,
    4282, 4296, 4308, 4318, 4331, 4341, 4350, 4360, 4373, 4387, 4396, 4407, 4418, 4434, 4448, 4457,
    4469, 4482, 4494, 4507, 4521, 4531, 4545, 4557, 4569, 4583, 4596, 4609, 4621, 4637, 4654, 4666,
    4677, 4687, 4697, 4709, 4722, 4733, 4744, 4756, 4773, 4789, 4798, 4807, 4822, 4836, 4850, 4860,
    4873, 4887, 4899, 4910, 4921, 4934, 4948, 4958, 4971, 4985, 5003, 5014, 5027, 5039, 5050, 5063,
    5074, 5086, 5096, 5106, 5124, 5140, 5155, 5166, 5179, 5193, 5209, 5221, 5232, 5250, 5262, 5277,
    5293, 5308, 5327, 5342, 5356, 5374, 5390, 5408, 5430, 5448, 5464, 5477, 5495, 5513, 5534, 5552,
    5568, 5584, 5599, 5615, 5628, 5646, 5665, 5684, 5699, 5712, 5727, 5747, 5762, 5778, 5796, 5814,
    5828, 5848, 5859, 5875, 5886, 5897, 5912, 5926, 5940, 5955, 5974, 5988, 6007, 6019, 6022, 6039,
    6057, 6064, 6068, 6071, 6076, 6080, 6083, 6090, 6097, 6106, 6115, 6125, 6135, 6145, 6154, 6163,
    6172, 6181, 6190, 6199, 6208, 6217, 6226, 6235, 6245, 6255, 6265, 6275, 6285, 6294, 6303, 6312,
    6321, 6330, 6339, 6348, 6357, 6365, 6378, 6385, 6398, 6405, 6413, 6429, 6443, 6459, 6472, 6486,
    6501, 6514, 6531, 6546, 6562, 6577, 6592, 6607, 6624, 6637, 6653, 6668, 6683, 6701, 6716, 6729,
    6747, 6758, 6770, 6781, 6794, 6810, 6823, 6840, 6853, 6865, 6881, 6893, 6906, 6919, 6933, 6944,
    6956, 6972, 6985, 6996, 7007, 7020, 7037, 7052, 7066, 7083, 7096, 7108, 7124, 7138, 7151, 7166,
    7182, 7197, 7209, 7223, 7236, 7250, 7266, 7279, 7292, 7309, 7322, 7329, 7331, 7338, 7341, 7346,
    7351, 7355, 7364, 7372, 7375, 7382, 7401, 7414, 7430, 7442, 7455, 7471, 7482, 7497, 7513, 7527,
    7541, 7545, 7551, 7558, 7563, 7572, 7577, 7580, 7596, 7610, 7624, 7627, 7634, 7640, 7642, 7649,
    7661, 7677, 7697, 7712, 7725, 7739, 7752, 7769, 7784, 7796, 7812, 7829, 7844, 7863, 7875, 7891,
    7907, 7921, 7939, 7953, 7970, 7984, 8001, 8015, 8028, 8040, 8055, 8069, 8086, 8099, 8115, 8130,
    8144, 8164, 8181, 8195, 8208, 8222, 8236, 8253, 8265, 8277, 8291, 8302, 8308, 8316, 8319, 8326,
    8329, 8332, 8341, 8347, 8350, 8359, 8368, 8379, 8389, 8399, 8414, 8424, 8433, 8450, 8461, 8472,
    8482, 8490, 8493, 8497, 8500, 8504,
]

LowerByte(c: u8): u8 {
    return if c >= b'A' && c <= b'Z' { c + 32 } else { c }
}

CompareAsciiLower(x: []u8, y: []u8): int {
    n := if x.Len() < y.Len() { x.Len() } else { y.Len() }
    for i in 0..n {
        lx := LowerByte(x[i])
        ly := LowerByte(y[i])
        if lx != ly {
            return if lx < ly { -1 } else { 1 }
        }
    }
    if x.Len() == y.Len() {
        return 0
    }
    return if x.Len() < y.Len() { -1 } else { 1 }
}

/// Finds the canonical table index matching `name` ASCII-case-insensitively in `std.time.tzdata`, or `none`.
export GetAvailableNamedTimeZoneIndex(name: []u8): ?u16 {
    // 1. Binary search the ASCII-lowercase sorted TzNameText table.
    t := TzNameText.AsBytes()
    var lo := 0
    var hi := TzNameCount
    for lo < hi {
        mid := lo + (hi - lo) / 2
        start := if mid == 0 { 0 } else { int(TzNameEnd[mid - 1]) }
        end := int(TzNameEnd[mid])
        c := CompareAsciiLower(t[start..end], name)
        if c == 0 {
            return some(Trunc[u16](mid))
        }
        if c < 0 {
            lo = mid + 1
        } else {
            hi = mid
        }
    }
    return none
}

/// Returns the canonical IANA zone name for table index `idx` (`0..TzNameCount-1`).
export TzNameByIdx(idx: u16): str {
    i := int(idx)
    if i < 0 || i >= TzNameCount {
        return "UTC"
    }
    start := if i == 0 { 0 } else { int(TzNameEnd[i - 1]) }
    end := int(TzNameEnd[i])
    return TzNameText[start..end]
}

/// Returns the canonical IANA zone name for `tz`, or `""` for a fixed-offset zone.
export TimeZoneName(tz: &TimeZoneInfo): str {
    if tz.is_offset {
        return ""
    }
    return TzNameByIdx(tz.name_idx)
}

/// Builds a `TimeZoneInfo` representing `"UTC"`.
export MakeUtcTimeZoneInfo(): TimeZoneInfo {
    return TimeZoneInfo(is_offset: false, name_idx: UtcTzIndex, offset_ns: 0)
}

/// Builds a fixed-offset `TimeZoneInfo` with offset `offset_ns`.
export MakeOffsetTimeZoneInfo(offset_ns: i64): TimeZoneInfo {
    return TimeZoneInfo(is_offset: true, name_idx: 0, offset_ns: offset_ns)
}

/// Builds a named IANA `TimeZoneInfo` if `name` resolves in `std.time.tzdata`, else `none`.
export MakeNamedTimeZoneInfo(name: []u8): ?TimeZoneInfo {
    idx := GetAvailableNamedTimeZoneIndex(name) else { return none }
    return some(TimeZoneInfo(is_offset: false, name_idx: idx, offset_ns: 0))
}

// Temporal 11.6.1 GetAvailableNamedTimeZoneIdentifier (sec-getavailablenamedtimezoneidentifier)
/// Finds the canonical-cased IANA zone name matching `name` ASCII-case-insensitively in `std.time.tzdata`, or `none`.
export GetAvailableNamedTimeZoneIdentifier(name: []u8): ?str {
    idx := GetAvailableNamedTimeZoneIndex(name) else { return none }
    return some(TzNameByIdx(idx))
}

// --- Zero-allocation TZif v2+ transition & POSIX TZ footer evaluator ---

const TzifHeaderLen: int = 44
const MinUtoff: i64 = -89_999
const MaxUtoff: i64 = 93_599
const NoStartSec: i64 = -9_223_372_036_854_775_807 - 1
const NoEndSec: i64 = 9_223_372_036_854_775_807

const RuleNone: u8 = 0
const RuleFixed: u8 = 1
const RuleDst: u8 = 2

const DateJulian: u8 = 0
const DateZero: u8 = 1
const DateMonth: u8 = 2

struct TzRuleDate {
    form: u8
    day: int
    month: int
    week: int
    secs: i64
}

struct TzRule {
    kind: u8
    std: i32
    dst: i32
    start: TzRuleDate
    end: TzRuleDate
}

struct TzPeriod {
    start: i64
    end: i64
    off: i32
}

struct TzifView {
    data: []u8
    body: int
    timecnt: int
    typecnt: int
    charcnt: int
    tb: int
    first_off: i32
    rule: TzRule
}

NoTzRule(): TzRule {
    d := TzRuleDate(form: DateMonth, day: 0, month: 1, week: 1, secs: 0)
    return TzRule(kind: RuleNone, std: 0, dst: 0, start: d, end: d)
}

Be32(data: []u8, i: int): u32 {
    return (u32(data[i]) << 24) | (u32(data[i + 1]) << 16) | (u32(data[i + 2]) << 8) | u32(data[i + 3])
}

Be64(data: []u8, i: int): i64 {
    hi := u64(Be32(data, i))
    lo := u64(Be32(data, i + 4))
    return Trunc[i64]((hi << 32) | lo)
}

struct TzifHeader {
    version: u8
    isutcnt: int
    isstdcnt: int
    leapcnt: int
    timecnt: int
    typecnt: int
    charcnt: int
}

ReadTzifHeader(data: []u8, at: int): ?TzifHeader {
    if data.Len() - at < TzifHeaderLen {
        return none
    }
    if data[at] != b'T' || data[at + 1] != b'Z' || data[at + 2] != b'i' || data[at + 3] != b'f' {
        return none
    }
    v := data[at + 4]
    if v != 0 && v != b'2' && v != b'3' && v != b'4' {
        return none
    }
    var c: [6]int = [0; 6]
    for k in 0..6 {
        n := Be32(data, at + 20 + 4 * k)
        if Cast[int](n) > data.Len() {
            return none
        }
        c[k] = int(n)
    }
    return some(TzifHeader(version: v, isutcnt: c[0], isstdcnt: c[1], leapcnt: c[2], timecnt: c[3], typecnt: c[4], charcnt: c[5]))
}

TzifBlockLen(h: &TzifHeader, tb: int): int {
    return h.timecnt * tb + h.timecnt + h.typecnt * 6 + h.charcnt + h.leapcnt * (tb + 4) + h.isstdcnt + h.isutcnt
}

IsAsciiAlpha(c: u8): bool {
    return (c >= b'a' && c <= b'z') || (c >= b'A' && c <= b'Z')
}

IsAsciiDigit(c: u8): bool {
    return c >= b'0' && c <= b'9'
}

struct RuleScan {
    s: []u8
    i: int
}

RuleScan.Name(mut self): bool {
    s := self.s
    if self.i < s.Len() && s[self.i] == b'<' {
        var j := self.i + 1
        for j < s.Len() && s[j] != b'>' {
            c := s[j]
            if !IsAsciiAlpha(c) && !IsAsciiDigit(c) && c != b'+' && c != b'-' {
                return false
            }
            j += 1
        }
        if j >= s.Len() || j - self.i - 1 < 3 {
            return false
        }
        self.i = j + 1
        return true
    }
    var j := self.i
    for j < s.Len() && IsAsciiAlpha(s[j]) {
        j += 1
    }
    if j - self.i < 3 {
        return false
    }
    self.i = j
    return true
}

RuleScan.Num(mut self, lo: int, hi: int, max: int): ?int {
    s := self.s
    var v := 0
    var k := 0
    for self.i < s.Len() && k < hi && IsAsciiDigit(s[self.i]) {
        v = v * 10 + int(s[self.i] - b'0')
        self.i += 1
        k += 1
    }
    if k < lo || v > max {
        return none
    }
    return some(v)
}

RuleScan.Offset(mut self, max: int): ?i64 {
    s := self.s
    var neg := false
    if self.i < s.Len() && (s[self.i] == b'+' || s[self.i] == b'-') {
        neg = s[self.i] == b'-'
        self.i += 1
    }
    h := self.Num(1, 3, max) else {
        return none
    }
    var secs := Cast[i64](h) * 3600
    if self.i < s.Len() && s[self.i] == b':' {
        self.i += 1
        m := self.Num(2, 2, 59) else {
            return none
        }
        secs += Cast[i64](m) * 60
        if self.i < s.Len() && s[self.i] == b':' {
            self.i += 1
            sec := self.Num(2, 2, 59) else {
                return none
            }
            secs += Cast[i64](sec)
        }
    }
    return some(if neg { -secs } else { secs })
}

RuleScan.Date(mut self): ?TzRuleDate {
    s := self.s
    if self.i >= s.Len() {
        return none
    }
    var d := TzRuleDate(form: DateZero, day: 0, month: 0, week: 0, secs: 7200)
    if s[self.i] == b'J' {
        self.i += 1
        n := self.Num(1, 3, 365) else {
            return none
        }
        if n < 1 {
            return none
        }
        d.form = DateJulian
        d.day = n
    } else if s[self.i] == b'M' {
        self.i += 1
        m := self.Num(1, 2, 12) else {
            return none
        }
        if m < 1 || self.i >= s.Len() || s[self.i] != b'.' {
            return none
        }
        self.i += 1
        w := self.Num(1, 1, 5) else {
            return none
        }
        if w < 1 || self.i >= s.Len() || s[self.i] != b'.' {
            return none
        }
        self.i += 1
        wd := self.Num(1, 1, 6) else {
            return none
        }
        d.form = DateMonth
        d.month = m
        d.week = w
        d.day = wd
    } else {
        n := self.Num(1, 3, 365) else {
            return none
        }
        d.day = n
    }
    if self.i < s.Len() && s[self.i] == b'/' {
        self.i += 1
        t := self.Offset(167) else {
            return none
        }
        d.secs = t
    }
    return some(d)
}

ParseTzRule(s: []u8): ?TzRule {
    var r := NoTzRule()
    if s.Len() == 0 {
        return some(r)
    }
    var p := RuleScan(s: s, i: 0)
    if !p.Name() {
        return none
    }
    std_off := p.Offset(24) else {
        return none
    }
    r.std = Cast[i32](-std_off)
    r.kind = RuleFixed
    if p.i == s.Len() {
        return some(r)
    }
    if !p.Name() {
        return none
    }
    r.kind = RuleDst
    r.dst = r.std + 3600
    if p.i < s.Len() && s[p.i] != b',' {
        dst_off := p.Offset(24) else {
            return none
        }
        r.dst = Cast[i32](-dst_off)
    }
    if p.i == s.Len() {
        r.start = TzRuleDate(form: DateMonth, day: 0, month: 3, week: 2, secs: 7200)
        r.end = TzRuleDate(form: DateMonth, day: 0, month: 11, week: 1, secs: 7200)
        return some(r)
    }
    if s[p.i] != b',' {
        return none
    }
    p.i += 1
    r.start = p.Date() else {
        return none
    }
    if p.i >= s.Len() || s[p.i] != b',' {
        return none
    }
    p.i += 1
    r.end = p.Date() else {
        return none
    }
    if p.i != s.Len() {
        return none
    }
    return some(r)
}

RuleDayOfYear(y: i64, d: &TzRuleDate): i64 {
    if d.form == DateJulian {
        n := Cast[i64](d.day - 1)
        return if MathematicalInLeapYear(y) == 1 && d.day >= 60 { n + 1 } else { n }
    }
    if d.form == DateZero {
        return Cast[i64](d.day)
    }
    first := EpochDaysFromISODate(ISODate(year: y, month: Cast[i32](d.month), day: 1))
    wd1 := Cast[int](FloorModI64(first + 4, 7))
    var day := 1 + (d.day - wd1 + 7) % 7 + 7 * (d.week - 1)
    dim := Cast[int](ISODaysInMonth(y, Cast[i32](d.month)))
    if day > dim {
        day -= 7
    }
    return first + Cast[i64](day - 1) - EpochDaysFromISODate(ISODate(year: y, month: 1, day: 1))
}

TzRule.At(&self, u: i64): TzPeriod {
    if self.kind != RuleDst {
        return TzPeriod(start: NoStartSec, end: NoEndSec, off: self.std)
    }
    y := EpochDaysToISODate(FloorDivI64(u, SecondsPerDay)).year
    abs := EpochDaysFromISODate(ISODate(year: y, month: 1, day: 1)) * SecondsPerDay
    next := EpochDaysFromISODate(ISODate(year: y + 1, month: 1, day: 1)) * SecondsPerDay
    var s := abs + RuleDayOfYear(y, &self.start) * SecondsPerDay + self.start.secs - Cast[i64](self.std)
    var e := abs + RuleDayOfYear(y, &self.end) * SecondsPerDay + self.end.secs - Cast[i64](self.dst)
    var outer := self.std
    var inner := self.dst
    if e < s {
        tmp_t := s
        s = e
        e = tmp_t
        tmp_o := outer
        outer = inner
        inner = tmp_o
    }
    if u < s {
        return TzPeriod(start: abs, end: if s < next { s } else { next }, off: outer)
    }
    if u >= e {
        return TzPeriod(start: if e > abs { e } else { abs }, end: next, off: outer)
    }
    return TzPeriod(start: if s > abs { s } else { abs }, end: if e < next { e } else { next }, off: inner)
}

OpenTzif(data: []u8): ?TzifView {
    h1 := ReadTzifHeader(data, 0) else {
        return none
    }
    var h := h1
    var body := TzifHeaderLen
    var tb := 4
    var r := NoTzRule()
    if h1.version == 0 {
        if TzifHeaderLen + TzifBlockLen(&h1, 4) != data.Len() {
            return none
        }
    } else {
        at := TzifHeaderLen + TzifBlockLen(&h1, 4)
        h2 := ReadTzifHeader(data, at) else {
            return none
        }
        if h2.version != h1.version {
            return none
        }
        h = h2
        body = at + TzifHeaderLen
        tb = 8
        foot := body + TzifBlockLen(&h2, 8)
        if foot >= data.Len() || data[foot] != 0x0A || data[data.Len() - 1] != 0x0A || data.Len() - foot < 2 {
            return none
        }
        tz_rule := data[foot + 1..data.Len() - 1]
        r = ParseTzRule(tz_rule) else {
            return none
        }
    }
    if h.typecnt < 1 || h.typecnt > 256 || h.charcnt < 1 || data.Len() - body < TzifBlockLen(&h, tb) {
        return none
    }
    types := body + h.timecnt * tb + h.timecnt
    first := Cast[i64](Trunc[i32](Be32(data, types)))
    if first < MinUtoff || first > MaxUtoff {
        return none
    }
    return some(TzifView(
        data: data,
        body: body,
        timecnt: h.timecnt,
        typecnt: h.typecnt,
        charcnt: h.charcnt,
        tb: tb,
        first_off: Cast[i32](first),
        rule: r,
    ))
}

TzifView.Trans(&self, i: int): i64 {
    if self.tb == 8 {
        return Be64(self.data, self.body + 8 * i)
    }
    return Cast[i64](Trunc[i32](Be32(self.data, self.body + 4 * i)))
}

TzifView.OffAtIndex(&self, i: int): ?i32 {
    k := int(self.data[self.body + self.timecnt * self.tb + i])
    if k >= self.typecnt {
        return none
    }
    types := self.body + self.timecnt * self.tb + self.timecnt
    utoff := Cast[i64](Trunc[i32](Be32(self.data, types + 6 * k)))
    if utoff < MinUtoff || utoff > MaxUtoff {
        return none
    }
    return some(Cast[i32](utoff))
}

TzifView.IndexAt(&self, u: i64): int {
    if self.timecnt == 0 || u < self.Trans(0) {
        return -1
    }
    var lo := 0
    var hi := self.timecnt
    for hi - lo > 1 {
        mid := lo + (hi - lo) / 2
        if self.Trans(mid) <= u {
            lo = mid
        } else {
            hi = mid
        }
    }
    return lo
}

TzifView.OffsetAt(&self, u: i64): ?i32 {
    n := self.timecnt
    if n == 0 {
        return some(if self.rule.kind == RuleNone { self.first_off } else { self.rule.At(u).off })
    }
    if u < self.Trans(0) {
        return some(self.first_off)
    }
    i := self.IndexAt(u)
    if i == n - 1 && self.rule.kind != RuleNone {
        return some(self.rule.At(u).off)
    }
    return self.OffAtIndex(i)
}

TzifView.PeriodOf(&self, i: int, u: i64): ?TzPeriod {
    n := self.timecnt
    if n == 0 {
        if self.rule.kind == RuleNone {
            return some(TzPeriod(start: NoStartSec, end: NoEndSec, off: self.first_off))
        }
        return some(self.rule.At(u))
    }
    if i < 0 {
        return some(TzPeriod(start: NoStartSec, end: self.Trans(0), off: self.first_off))
    }
    off := self.OffAtIndex(i) else { return none }
    if i < n - 1 {
        return some(TzPeriod(start: self.Trans(i), end: self.Trans(i + 1), off: off))
    }
    if self.rule.kind == RuleNone {
        return some(TzPeriod(start: self.Trans(i), end: NoEndSec, off: off))
    }
    p := self.rule.At(u)
    ti := self.Trans(i)
    return some(TzPeriod(start: if p.start < ti { ti } else { p.start }, end: p.end, off: p.off))
}

// ECMA-262 21.4.1.21 GetNamedTimeZoneOffsetNanoseconds (sec-getnamedtimezoneoffsetnanoseconds)
/// Returns the UTC offset in nanoseconds of named IANA zone `iana_name` at `epoch_ns`, or `none` if unknown.
export GetNamedTimeZoneOffsetNanoseconds(iana_name: str, epoch_ns: num.I128): ?i64 {
    data := tzdata.Database.find(iana_name) else {
        return none
    }
    tz := OpenTzif(data) else {
        return none
    }
    sec_i128 := epoch_ns.DivFloorI64(NsPerSecond) else {
        return none
    }
    sec := sec_i128.ToI64() else {
        return none
    }
    off_sec := tz.OffsetAt(sec) else {
        return none
    }
    return some(Cast[i64](off_sec) * NsPerSecond)
}

/// Resolves `tz` at `epoch_ns` to its exact UTC offset in nanoseconds.
export GetTimeZoneOffsetNanoseconds(tz: &TimeZoneInfo, epoch_ns: num.I128): ?i64 {
    if tz.is_offset {
        return some(tz.offset_ns)
    }
    return GetNamedTimeZoneOffsetNanoseconds(TimeZoneName(tz), epoch_ns)
}

// ECMA-262 21.4.1.20 GetNamedTimeZoneEpochNanoseconds (sec-getnamedtimezoneepochnanoseconds)
/// Returns the 0, 1, or 2 possible UTC epoch nanosecond instants for wall time `iso_dt` in IANA zone `iana_name`.
export GetNamedTimeZoneEpochNanoseconds(iana_name: str, iso_dt: ISODateTime): ?(count: int, ep0: num.I128, ep1: num.I128) {
    data := tzdata.Database.find(iana_name) else {
        return none
    }
    tz := OpenTzif(data) else {
        return none
    }
    local_days := EpochDaysFromISODate(iso_dt.date)
    t := iso_dt.time
    local_sec := local_days * SecondsPerDay + Cast[i64](t.hour) * 3600 + Cast[i64](t.minute) * 60 + Cast[i64](t.second)
    sub_ns := Cast[i64](t.millisecond) * NsPerMs + Cast[i64](t.microsecond) * NsPerUs + Cast[i64](t.nanosecond)

    // Walk periods within [local_sec - 2 days, local_sec + 2 days].
    window := 2 * SecondsPerDay
    var u := local_sec - window
    end := local_sec + window
    var i := tz.IndexAt(u)
    var count := 0
    var ep0 := num.I128Zero
    var ep1 := num.I128Zero
    for u <= end {
        p := tz.PeriodOf(i, u) else { return none }
        cand_sec := local_sec - Cast[i64](p.off)
        if cand_sec >= p.start && cand_sec < p.end {
            cand_ns := num.I128.FromI64(cand_sec).MulI64(NsPerSecond) else { return none }
            cand_full := cand_ns.AddI64(sub_ns) else { return none }
            if count == 0 {
                ep0 = cand_full
                count = 1
            } else if !cand_full.Eq(&ep0) && count == 1 {
                ep1 = cand_full
                count = 2
            }
        }
        if p.end == NoEndSec {
            break
        }
        u = p.end
        if i < tz.timecnt - 1 && u >= tz.Trans(i + 1) {
            i += 1
        }
    }
    if count == 2 && ep1.Cmp(ep0) < 0 {
        tmp := ep0
        ep0 = ep1
        ep1 = tmp
    }
    return some((count: count, ep0: ep0, ep1: ep1))
}

/// Formats a fixed minute-precision offset `offset_ns` (`[-23:59, +23:59]` * `NsPerMinute`) as `[+-]HH:MM`.
export FormatOffsetTimeZoneIdentifier(offset_ns: i64): [6]u8 {
    var buf: [6]u8 = [0; 6]
    var mins := offset_ns / NsPerMinute
    if mins < 0 {
        buf[0] = b'-'
        mins = -mins
    } else {
        buf[0] = b'+'
    }
    h := Cast[i32](mins / 60)
    m := Cast[i32](mins % 60)
    buf[1] = Trunc[u8](48 + h / 10)
    buf[2] = Trunc[u8](48 + h % 10)
    buf[3] = b':'
    buf[4] = Trunc[u8](48 + m / 10)
    buf[5] = Trunc[u8](48 + m % 10)
    return buf
}

// --- Disambiguation, Start-of-Day, and Transition Search (`Temporal` 6.5 / 11.6) ---

/// Offset behavior mode for `InterpretISODateTimeOffset`.
export enum OffsetBehavior: u8 {
    Wall
    ExactZ
    Option
}

/// Offset match mode for `InterpretISODateTimeOffset`.
export enum OffsetMatchBehavior: u8 {
    Exact
    Minutes
}

// Temporal 11.6.8 GetPossibleEpochNanoseconds (sec-temporal-getpossibleepochnanoseconds)
/// Returns the 0, 1, or 2 possible UTC epoch nanosecond instants for `iso_dt` in `tz`.
export GetPossibleEpochNanoseconds(tz: &TimeZoneInfo, iso_dt: ISODateTime): ?(count: int, ep0: num.I128, ep1: num.I128) {
    if tz.is_offset {
        utc_ns := GetUTCEpochNanoseconds(iso_dt) else { return none }
        ep := utc_ns.SubI64(tz.offset_ns) else { return none }
        return some((count: 1, ep0: ep, ep1: num.I128Zero))
    }
    return GetNamedTimeZoneEpochNanoseconds(TimeZoneName(tz), iso_dt)
}

/// Rounds `offset_ns` to nearest minute (`RoundNumberToIncrement(..., 60s, HalfExpand)`) for `OffsetMatchBehavior.Minutes`.
RoundOffsetToMinutes(offset_ns: i64): i64 {
    r := RoundNumberToIncrement(num.I128.FromI64(offset_ns), num.I128.FromI64(NsPerMinute), RoundingMode.HalfExpand) else {
        return offset_ns
    }
    return r.ToI64() else { offset_ns }
}

// Temporal 11.6.9 DisambiguatePossibleEpochNanoseconds (sec-temporal-disambiguatepossibleepochnanoseconds)
/// Disambiguates `possible` (or `iso_dt` in `tz` when `possible` is empty) under `disambiguation`, validating epoch bounds.
export DisambiguatePossibleEpochNanoseconds(
    tz: &TimeZoneInfo,
    iso_dt: ISODateTime,
    disambiguation: TemporalDisambiguation,
): ?num.I128 {
    poss := GetPossibleEpochNanoseconds(tz, iso_dt) else { return none }
    if poss.count == 1 {
        if !IsValidEpochNanoseconds(poss.ep0) {
            return none
        }
        return some(poss.ep0)
    }
    if poss.count == 2 {
        if disambiguation == TemporalDisambiguation.Reject {
            return none
        }
        chosen := if disambiguation == TemporalDisambiguation.Later { poss.ep1 } else { poss.ep0 }
        if !IsValidEpochNanoseconds(chosen) {
            return none
        }
        return some(chosen)
    }
    // Spring-forward gap (`poss.count == 0`).
    if disambiguation == TemporalDisambiguation.Reject {
        return none
    }
    utc_ns := GetUTCEpochNanoseconds(iso_dt) else { return none }
    day_before := utc_ns.SubI64(NsPerDay) else { return none }
    day_after := utc_ns.AddI64(NsPerDay) else { return none }
    off_before := GetTimeZoneOffsetNanoseconds(tz, day_before) else { return none }
    off_after := GetTimeZoneOffsetNanoseconds(tz, day_after) else { return none }
    corr := off_after - off_before
    shift := if disambiguation == TemporalDisambiguation.Earlier { -corr } else { corr }
    base_tod := num.I128.FromI64(TimeRecordToNs(iso_dt.time)).AddI64(shift) else { return none }
    dr := base_tod.DivRemFloorI64(NsPerDay) else { return none }
    carry := dr.q.ToI64() else { return none }
    shifted_date := BalanceISODate(iso_dt.date.year, Cast[i64](iso_dt.date.month), Cast[i64](iso_dt.date.day) + carry)
    shifted_dt := ISODateTime(date: shifted_date, time: NsToTimeRecord(dr.r))
    shifted_poss := GetPossibleEpochNanoseconds(tz, shifted_dt) else { return none }
    if shifted_poss.count == 0 {
        return none
    }
    res := if disambiguation != TemporalDisambiguation.Earlier && shifted_poss.count == 2 {
        shifted_poss.ep1
    } else {
        shifted_poss.ep0
    }
    if !IsValidEpochNanoseconds(res) {
        return none
    }
    return some(res)
}

// Temporal 11.6.10 GetEpochNanosecondsFor (sec-temporal-getepochnanosecondsfor)
/// Computes epoch nanoseconds for `iso_dt` in `tz` with `disambiguation`.
export GetEpochNanosecondsFor(tz: &TimeZoneInfo, iso_dt: ISODateTime, disambiguation: TemporalDisambiguation): ?num.I128 {
    return DisambiguatePossibleEpochNanoseconds(tz, iso_dt, disambiguation)
}

// Temporal 6.5.2 InterpretISODateTimeOffset (sec-temporal-interpretisodatetimeoffset)
/// Resolves `iso_dt` + optional offset / `'Z'` against `tz` under `offset_behavior`, `match_behavior`, `offset_option`, and `disambiguation`.
export InterpretISODateTimeOffset(
    iso_dt: ISODateTime,
    offset_behavior: OffsetBehavior,
    offset_ns: i64,
    match_behavior: OffsetMatchBehavior,
    tz: &TimeZoneInfo,
    disambiguation: TemporalDisambiguation,
    offset_option: TemporalOffsetOption,
): ?num.I128 {
    if offset_behavior == OffsetBehavior.ExactZ {
        ns := GetUTCEpochNanoseconds(iso_dt) else { return none }
        if !IsValidEpochNanoseconds(ns) {
            return none
        }
        return some(ns)
    }
    if offset_behavior == OffsetBehavior.Wall || offset_option == TemporalOffsetOption.Ignore {
        return DisambiguatePossibleEpochNanoseconds(tz, iso_dt, disambiguation)
    }
    if offset_option == TemporalOffsetOption.Use {
        utc_ns := GetUTCEpochNanoseconds(iso_dt) else { return none }
        ns := utc_ns.SubI64(offset_ns) else { return none }
        if !IsValidEpochNanoseconds(ns) {
            return none
        }
        return some(ns)
    }
    // For Prefer and Reject the wall-clock date must pass the ISO day
    // check before we compare offsets. Use and Ignore resolve the instant directly.
    if !CheckISODaysRange(iso_dt.date) {
        return none
    }
    poss := GetPossibleEpochNanoseconds(tz, iso_dt) else { return none }
    if poss.count >= 1 {
        cand_off0 := GetTimeZoneOffsetNanoseconds(tz, poss.ep0) else { return none }
        matched0 := if match_behavior == OffsetMatchBehavior.Minutes {
            RoundOffsetToMinutes(cand_off0) == offset_ns
        } else {
            cand_off0 == offset_ns
        }
        if matched0 {
            if !IsValidEpochNanoseconds(poss.ep0) {
                return none
            }
            return some(poss.ep0)
        }
    }
    if poss.count == 2 {
        cand_off1 := GetTimeZoneOffsetNanoseconds(tz, poss.ep1) else { return none }
        matched1 := if match_behavior == OffsetMatchBehavior.Minutes {
            RoundOffsetToMinutes(cand_off1) == offset_ns
        } else {
            cand_off1 == offset_ns
        }
        if matched1 {
            if !IsValidEpochNanoseconds(poss.ep1) {
                return none
            }
            return some(poss.ep1)
        }
    }
    if offset_option == TemporalOffsetOption.Reject {
        return none
    }
    return DisambiguatePossibleEpochNanoseconds(tz, iso_dt, disambiguation)
}

TzifView.OffBefore(&self, i: int): ?i32 {
    if i == 0 {
        return some(self.first_off)
    }
    return self.OffAtIndex(i - 1)
}

TzifView.OffAfter(&self, i: int): ?i32 {
    if i == self.timecnt - 1 && self.rule.kind != RuleNone {
        return some(self.rule.At(self.Trans(i)).off)
    }
    return self.OffAtIndex(i)
}

TzRule.YearTransitions(&self, y: i64): (t1: i64, t2: i64) {
    abs := EpochDaysFromISODate(ISODate(year: y, month: 1, day: 1)) * SecondsPerDay
    s := abs + RuleDayOfYear(y, &self.start) * SecondsPerDay + self.start.secs - Cast[i64](self.std)
    e := abs + RuleDayOfYear(y, &self.end) * SecondsPerDay + self.end.secs - Cast[i64](self.dst)
    return if s <= e { (t1: s, t2: e) } else { (t1: e, t2: s) }
}

// Temporal 11.6.4 GetNamedTimeZoneNextTransition (sec-getnamedtimezonenexttransition)
/// Returns the first UTC offset transition strictly after `epoch_ns` within `[-8.64e21, +8.64e21]`, or `none`.
export GetNamedTimeZoneNextTransition(tz: &TimeZoneInfo, epoch_ns: num.I128): ?num.I128 {
    if tz.is_offset {
        return none
    }
    data := tzdata.Database.find(TimeZoneName(tz)) else { return none }
    tzif := OpenTzif(data) else { return none }
    sec_floor := (epoch_ns.DivFloorI64(NsPerSecond) else { return none }).ToI64() else { return none }

    var start_idx := 0
    if tzif.timecnt > 0 {
        idx := tzif.IndexAt(sec_floor)
        start_idx = if idx < 0 { 0 } else { idx + 1 }
        var i := start_idx
        for i < tzif.timecnt {
            t_sec := tzif.Trans(i)
            ob := tzif.OffBefore(i) else { return none }
            oa := tzif.OffAfter(i) else { return none }
            if t_sec > sec_floor && oa != ob {
                cand := num.I128.FromI64(t_sec).MulI64(NsPerSecond) else { return none }
                if !IsValidEpochNanoseconds(cand) {
                    return none
                }
                return some(cand)
            }
            i += 1
        }
    }

    if tzif.rule.kind == RuleDst && tzif.rule.std != tzif.rule.dst {
        last_hist := if tzif.timecnt > 0 { tzif.Trans(tzif.timecnt - 1) } else { NoStartSec }
        min_sec := if last_hist > sec_floor { last_hist } else { sec_floor }
        y := EpochDaysToISODate(FloorDivI64(min_sec, SecondsPerDay)).year
        for k in 0..3 {
            yt := tzif.rule.YearTransitions(y + Cast[i64](k))
            for cand_sec in [yt.t1, yt.t2] {
                if cand_sec > min_sec {
                    cand := num.I128.FromI64(cand_sec).MulI64(NsPerSecond) else { return none }
                    if !IsValidEpochNanoseconds(cand) {
                        return none
                    }
                    return some(cand)
                }
            }
        }
    }
    return none
}

// Temporal 11.6.5 GetNamedTimeZonePreviousTransition (sec-getnamedtimezoneprevioustransition)
/// Returns the last UTC offset transition strictly before `epoch_ns` within `[-8.64e21, +8.64e21]`, or `none`.
export GetNamedTimeZonePreviousTransition(tz: &TimeZoneInfo, epoch_ns: num.I128): ?num.I128 {
    if tz.is_offset {
        return none
    }
    data := tzdata.Database.find(TimeZoneName(tz)) else { return none }
    tzif := OpenTzif(data) else { return none }
    dr := epoch_ns.DivRemFloorI64(NsPerSecond) else { return none }
    q := dr.q.ToI64() else { return none }
    max_sec := if dr.r == 0 { q - 1 } else { q }

    if tzif.rule.kind == RuleDst && tzif.rule.std != tzif.rule.dst {
        last_hist := if tzif.timecnt > 0 { tzif.Trans(tzif.timecnt - 1) } else { NoStartSec }
        if max_sec > last_hist {
            y := EpochDaysToISODate(FloorDivI64(max_sec, SecondsPerDay)).year
            for k in 0..3 {
                yt := tzif.rule.YearTransitions(y - Cast[i64](k))
                for cand_sec in [yt.t2, yt.t1] {
                    if cand_sec <= max_sec && cand_sec > last_hist {
                        cand := num.I128.FromI64(cand_sec).MulI64(NsPerSecond) else { return none }
                        if !IsValidEpochNanoseconds(cand) {
                            return none
                        }
                        return some(cand)
                    }
                }
            }
        }
    }

    if tzif.timecnt > 0 {
        var i := tzif.IndexAt(max_sec)
        for i >= 0 {
            t_sec := tzif.Trans(i)
            ob := tzif.OffBefore(i) else { return none }
            oa := tzif.OffAfter(i) else { return none }
            if t_sec <= max_sec && oa != ob {
                cand := num.I128.FromI64(t_sec).MulI64(NsPerSecond) else { return none }
                if !IsValidEpochNanoseconds(cand) {
                    return none
                }
                return some(cand)
            }
            i -= 1
        }
    }
    return none
}

// Temporal 6.5.9 GetStartOfDay (sec-temporal-getstartofday)
/// Returns the first epoch nanosecond instant of `iso_date` in `tz` (handling midnight DST gaps), or `none` if out of range.
export GetStartOfDay(tz: &TimeZoneInfo, iso_date: ISODate): ?num.I128 {
    midnight := ISODateTime(date: iso_date, time: MidnightTimeRecord())
    poss := GetPossibleEpochNanoseconds(tz, midnight) else { return none }
    if poss.count > 0 {
        if !IsValidEpochNanoseconds(poss.ep0) {
            return none
        }
        return some(poss.ep0)
    }
    // Midnight was skipped by a spring-forward transition; locate the transition instant landing on `iso_date`.
    approx_utc := GetUTCEpochNanoseconds(midnight) else { return none }
    var cur := approx_utc.SubI64(2 * NsPerDay) else { return none }
    limit := approx_utc.AddI64(2 * NsPerDay) else { return none }
    for cur.Cmp(limit) <= 0 {
        tr := GetNamedTimeZoneNextTransition(tz, cur) else { break }
        off := GetTimeZoneOffsetNanoseconds(tz, tr) else { return none }
        dt := GetISODateTimeFor(tr, off) else { return none }
        if CompareISODate(dt.date, iso_date) >= 0 {
            if !IsValidEpochNanoseconds(tr) {
                return none
            }
            return some(tr)
        }
        cur = tr
    }
    return none
}
