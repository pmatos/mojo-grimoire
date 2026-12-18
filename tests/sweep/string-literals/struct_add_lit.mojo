@fieldwise_init
struct P(Copyable):
    var x: Int

    def __add__(self, o: String) -> Int:
        return self.x + 10

def main():
    print(P(1) + "a")
