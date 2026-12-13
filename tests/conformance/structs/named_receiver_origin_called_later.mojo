@fieldwise_init
struct T(Copyable):
    var n: Int

    def swap(t, mut self: Int) -> ref [self] Int:
        return self


def main():
    var u = T(7)
    print(u.swap(missing))
