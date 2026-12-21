@fieldwise_init
struct P(Copyable):
    var x: Float32
    var y: Float64

    def norm2(self) -> Float64:
        return Float64(self.x) * Float64(self.x) + self.y * self.y


def main():
    var p = P(0.1, 0.2)
    print(p.x, p.y, p.norm2())
