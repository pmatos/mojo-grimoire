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


struct S:
    var a: Allocation[Int]

    def __init__(out self, n: Int):
        self.a = alloc(Layout[Int](length=n))
        self.a.unsafe_ptr().unsafe_write(n)

    def __deinit__(deinit self):
        print("free", self.a.unsafe_ptr()[])
        dealloc(self.a^)


def main():
    var s = S(3)
    print(s.a.unsafe_ptr()[], len(s.a))
