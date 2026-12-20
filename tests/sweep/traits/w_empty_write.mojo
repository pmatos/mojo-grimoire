@fieldwise_init
struct S(Writable):
    var n: Int

    def write_to(self, mut w: Some[Writer]):
        pass


def main():
    print("[", S(2), "]")
