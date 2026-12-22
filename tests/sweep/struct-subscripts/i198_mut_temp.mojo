@fieldwise_init
struct A(ImplicitlyCopyable):
    var n: Int

    def __add__(mut self, b: Int) -> Int:
        self.n += 1
        return self.n + b


def main():
    print(A(1) + 2)
