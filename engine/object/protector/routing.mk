// Why: cluster-wide validity cells can have dependents in multiple realms, requiring an abstract router to mark each realm's dependency byte.
// What: DepRouter interface and DepRouter implementation for DepTable.
// How: routes MarkInvalid(realm_id, code_index) calls directly to the target realm's DepTable, ignoring realm_id for single-realm DepTables.

/// Where a break sets dependency bytes (CT12.2): a cell's dependents list names, for each code object, the realm that
/// validated it, and the router finds that realm's dependency table. A realm cell's edges all name its own realm, so a
/// realm's `DepTable` is its own router; the cluster's router maps each realm of the cluster to its table (A-21).
export interface DepRouter {
    /// Sets `code_index`'s byte in realm `realm_id`'s dependency table to `DepInvalid`.
    MarkInvalid(&self, realm_id: u32, code_index: u32)
}

/// Realm scope (CT12.4): every edge of a realm cell names this table's realm.
impl DepRouter for DepTable {
    MarkInvalid(&self, realm_id: u32, code_index: u32) {
        _ = realm_id
        _ = self.Set(code_index, DepInvalid)
    }
}
