@fieldwise_init
struct S(Copyable):
    var i: Int

    def extend(self, k: Int) -> Int:
        return self.i + k


def main():
    var z = S(4)
    print(z.extend(3))
