from std.memory import Allocation, Layout, alloc


struct S:
    var a: Allocation[Int]

    def __init__(out self, n: Int):
        self.a = alloc(Layout[Int](length=n))


def main():
    var s = S(3)
