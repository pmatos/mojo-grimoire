@fieldwise_init
struct S:
    var n: Int

    def add(self, k: Int = 10) -> Int:
        return self.n + k


def main():
    var s = S(1)
    print(s.add())
    print(s.add(2))
