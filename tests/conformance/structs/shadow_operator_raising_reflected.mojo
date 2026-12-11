@fieldwise_init
struct B(Copyable):
    var n: Int

    def __radd__(self, a: A) raises -> Int:
        print("radd")
        return self.n + a.n


@fieldwise_init
struct A(Copyable):
    var n: Int

    def __add__(mut self, b: B) -> Int:
        print("add")
        return self.n + b.n


def use(a: A, b: B, take_shadow: Bool) -> Int:
    if take_shadow:
        var a = A(10)
        return a + b
    return 0


def main():
    print(use(A(1), B(2), True))
