@fieldwise_init
struct P(Equatable, Movable):
    var x: Int

    def __eq__(self, x: Int) -> Bool:
        return True


def main():
    var a = P(1)
    var b = P(2)
    print(1 == a)
