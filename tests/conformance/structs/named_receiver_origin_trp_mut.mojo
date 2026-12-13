@fieldwise_init
struct T(TrivialRegisterPassable):
    var n: Int

    def swap(mut t) -> ref [t] T:
        return t


def main():
    var u = T(7)
    print(1)
