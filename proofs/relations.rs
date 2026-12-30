verus! {
impl InstanceId {
    pub(crate) open spec fn at(self,r:Register)->Slot { Slot((self.0,r)) }

    pub(crate) open spec fn address(self,p:Place)->Slot {
        use Place::*;
        self.at(match p {
            Local(i)|Exception(Some(i))=>i,
            Result=>(u32::MAX-2) as u32,
            Exception(None)=>(u32::MAX-3) as u32,
            Outside=>(u32::MAX-4) as u32,
        })
    }
}
}
