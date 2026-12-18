@fieldwise_init
struct P(Copyable):
    var x: Int

    def __radd__(self, o: String) -> Int:
        return self.x + 1

def main():
    print("b" + P(1))
