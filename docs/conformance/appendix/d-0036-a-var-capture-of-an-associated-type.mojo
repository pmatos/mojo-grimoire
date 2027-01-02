trait Source:
    comptime Item: ImplicitlyCopyable & Deinitable & Writable

    def get(self) -> Self.Item:
        ...


@fieldwise_init
struct Number(Source):
    comptime Item = Int
    var n: Int

    def get(self) -> Int:
        return self.n


def run[S: Source](source: S):
    var item = source.get()

    def show() {var item}:
        print(item)

    show()


def main():
    run(Number(3))
