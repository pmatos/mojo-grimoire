@fieldwise_init
struct T(Copyable):
    var n: Int

    def swap(self, out r):
        r = None


def main():
    var u = T(7)
    u.swap()
    print(7)
