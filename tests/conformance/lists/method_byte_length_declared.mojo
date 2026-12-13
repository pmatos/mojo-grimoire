@fieldwise_init
struct Own(Movable):
    var a: Int

    def byte_length(self) -> Int:
        return self.a


def main():
    var p = Own(7)
    var xs: List[Own] = [Own(3)]
    print(p.byte_length(), xs.byte_length(), xs[0].byte_length())
