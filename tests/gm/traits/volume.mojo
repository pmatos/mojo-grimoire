trait Measurable:
    def volume(self) -> Int:
        ...


@fieldwise_init
struct Crate(Measurable):
    var width: Int
    var height: Int
    var depth: Int

    def volume(self) -> Int:
        return self.width * self.height * self.depth


def main():
    var box = Crate(2, 4, 6)
    print("volume", box.volume())
