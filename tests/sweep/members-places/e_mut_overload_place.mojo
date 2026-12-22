@fieldwise_init
struct A(ImplicitlyCopyable):
    var n: Int

    def add(mut self, k: Int) -> Int:
        self.n += k
        return self.n

    def two(mut self, k: Int) -> Int:
        self.n += k
        return self.n

    def two(mut self, k: String) -> Int:
        return 0


def main():
    var a = A(1)
    print(a.two(3))
