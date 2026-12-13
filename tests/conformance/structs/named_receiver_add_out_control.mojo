@fieldwise_init
struct T(Copyable):
    var n: Int

    def __add__(self, k: Int, out r: Int):
        r = self.n + k


def main():
    var u = T(7)
    print(u + 2, T.__add__(u, 3))
