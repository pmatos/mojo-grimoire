from std.memory import Allocation, Layout, alloc, dealloc


struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __init__(out self, *, copy: Self):
        print("copy", copy.n)
        self.n = copy.n + 100

    def __deinit__(deinit self):
        print("del", self.n)


struct Buf[S: Movable & Deinitable](Movable):
    var p: Pointer[Self.S, MutUntrackedOrigin]
    var n: Int
    var cap: Int

    def __init__(out self, cap: Int):
        self.p = alloc(Layout[Self.S](length=cap)).unsafe_leak()
        self.n = 0
        self.cap = cap

    def push(mut self, var v: Self.S):
        self.p.unsafe_offset(self.n).unsafe_write(v^)
        self.n += 1

    def at(self, i: Int) -> ref[MutUntrackedOrigin] Self.S:
        return self.p[unsafe_offset=i]

    def __deinit__(deinit self):
        for i in range(self.n):
            self.p.unsafe_offset(i).unsafe_deinit_pointee()
        dealloc(Allocation(unsafe_owned_ptr=self.p, layout=Layout[Self.S](length=self.cap)))


def main():
    var b = Buf[T](3)
    b.push(T(1))
    b.push(T(2))
    b.at(0).n = 7
    print(b.at(0).n, b.at(1).n)
    b.at(1) = T(9)
    print(b.n)
