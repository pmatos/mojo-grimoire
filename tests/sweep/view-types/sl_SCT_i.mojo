from std.builtin.builtin_slice import ContiguousSlice, StridedSlice


struct A(Movable):
    var a: Int

    def __init__(out self):
        self.a = 2

    def __getitem__(self, s: Slice) -> Int:
        print("Slice", Bool(s.start), Bool(s.end), Bool(s.step))
        return 1

    def __getitem__(self, s: ContiguousSlice) -> Int:
        print("Contiguous", Bool(s.start), Bool(s.end))
        return 1

    def __getitem__(self, s: StridedSlice) -> Int:
        print("Strided")
        return 1


def main():
    var a = A()
    print(a[0:1])
    print(a[0:1:1])
