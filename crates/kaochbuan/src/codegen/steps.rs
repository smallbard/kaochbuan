//! Steps of a memory access, most often none: a single pointer, null in that case, where `Box<[Step]>` takes two words in
//! every instruction.
use std::{
    alloc::{Layout, alloc, dealloc, handle_alloc_error},
    ops::{Deref, DerefMut},
    ptr::{NonNull, copy_nonoverlapping},
    slice::{from_raw_parts, from_raw_parts_mut},
};

use crate::codegen::bytecode::Step;

/// The first cell holds the length, the steps follow.
pub struct Steps(Option<NonNull<Step>>);
const _: () = assert!(size_of::<Step>() >= size_of::<usize>() && align_of::<Step>() >= align_of::<usize>());

impl Steps {
    fn new(v: &[Step]) -> Steps {
        if v.is_empty() {
            return Steps(None);
        }
        let layout = Self::layout(v.len());
        unsafe {
            let Some(p) = NonNull::new(alloc(layout) as *mut Step) else { handle_alloc_error(layout) };
            p.cast::<usize>().write(v.len());
            copy_nonoverlapping(v.as_ptr(), p.add(1).as_ptr(), v.len());
            Steps(Some(p))
        }
    }
    fn layout(n: usize) -> Layout {
        Layout::array::<Step>(n + 1).expect("too many steps")
    }
    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.0.is_none()
    }
}
impl Drop for Steps {
    #[inline]
    fn drop(&mut self) {
        if let Some(p) = self.0 {
            unsafe { dealloc(p.as_ptr() as *mut u8, Self::layout(p.cast::<usize>().read())) }
        }
    }
}
impl Deref for Steps {
    type Target = [Step];
    #[inline(always)]
    fn deref(&self) -> &[Step] {
        self.0.map_or(&[], |p| unsafe { from_raw_parts(p.add(1).as_ptr(), p.cast::<usize>().read()) })
    }
}
impl DerefMut for Steps {
    fn deref_mut(&mut self) -> &mut [Step] {
        self.0.map_or(&mut [], |p| unsafe { from_raw_parts_mut(p.add(1).as_ptr(), p.cast::<usize>().read()) })
    }
}
impl Clone for Steps {
    fn clone(&self) -> Steps {
        Steps::new(self)
    }
}
impl PartialEq for Steps {
    fn eq(&self, o: &Steps) -> bool {
        **self == **o
    }
}
impl From<Vec<Step>> for Steps {
    fn from(v: Vec<Step>) -> Steps {
        Steps::new(&v)
    }
}
impl<const N: usize> From<[Step; N]> for Steps {
    fn from(v: [Step; N]) -> Steps {
        Steps::new(&v)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn like_a_slice() {
        assert_eq!(size_of::<Steps>(), size_of::<usize>());
        for n in 0..5 {
            let v: Vec<Step> = (0..n).map(|i| Step::Index { local: i, stride: 7 }).collect();
            let mut s = Steps::from(v.clone());
            assert!(*s == *v && s.is_empty() == v.is_empty() && s.clone() == s);
            let before = s.clone();
            for x in s.iter_mut() {
                *x = Step::Deref;
            }
            assert!(s.iter().all(|x| *x == Step::Deref) && *before == *v);
        }
    }
}
