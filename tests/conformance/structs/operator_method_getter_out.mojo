@fieldwise_init
struct T(Copyable):
    var n: Int

    def __getitem__(self, a: Int, out r: Int):
        r = a


def main():
    var t = T(1)
    print(t[2])
