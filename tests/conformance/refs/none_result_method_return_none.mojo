@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def m(self, a: List[Int]) -> ref [a] None:
        return None


def main():
    print(1)
