from std.builtin.builtin_slice import ContiguousSlice, StridedSlice


struct A(Movable):
    var a: Int

    def __init__(out self):
        self.a = 2

    def __getitem__(ref self, s: ContiguousSlice) -> ref [self.a] Int:
        return self.a

def main():
    var a = A()
    a[1:2] = 5
    a[:] += 5
    print(a[1:2], a.a)
