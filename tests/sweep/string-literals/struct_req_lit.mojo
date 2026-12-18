@fieldwise_init
struct P(Copyable):
    var x: Int

    def __eq__(self, o: String) -> Bool:
        return True

def main():
    var p = P(1)
    print(p == "a")
