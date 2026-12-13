@fieldwise_init
struct T(Copyable):
    var n: Int

    def swap(t: T, k: Int) -> Int:
        return t.n + k

    def swap(self, k: Int) -> Int:
        return self.n


def main():
    print(1)
