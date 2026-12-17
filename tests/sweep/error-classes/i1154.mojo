@fieldwise_init
struct S(Movable):
    var x: Int

    def __bool__(self) -> Int:
        return self.x


def main():
    if S(1):
        print(1)
