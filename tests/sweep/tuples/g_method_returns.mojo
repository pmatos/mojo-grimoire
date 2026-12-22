@fieldwise_init
struct Box:
    var a: Int
    var b: Bool

    def both(self) -> Tuple[Int, Bool]:
        return (self.a, self.b)


def main():
    var b = Box(3, True)
    print(b.both())
    var x, y = b.both()
    print(x, y)
