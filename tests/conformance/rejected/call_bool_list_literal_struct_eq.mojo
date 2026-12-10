@fieldwise_init
struct T(Copyable):
    var k: Int

    def __eq__(self, o: Bool) -> Bool:
        return o

def main():
    var t = T(1)
    print(t == [1])
