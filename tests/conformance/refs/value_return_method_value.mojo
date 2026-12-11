@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def get(self) -> Int:
        return self.x


def f(a: List[S]) -> ref [a] Int:
    return a[0].get()


def main():
    print(1)
