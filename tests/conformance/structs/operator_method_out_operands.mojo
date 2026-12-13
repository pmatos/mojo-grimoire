@fieldwise_init
struct T(Copyable):
    var n: Int

    def __add__(self, a: Int, out r: Int):
        r = 1


def main():
    var t = T(1)
    print(t + 2)
