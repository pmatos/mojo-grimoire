def identity(ref x: Int) -> ref[x] Int:
    return x


def main():
    var a = 1
    var b = 2
    print(identity(identity(identity(identity(identity(identity(identity(identity(identity(identity(identity(identity(identity(identity(identity(identity(identity(identity(identity(identity(identity(identity(identity(identity(a)))))))))))))))))))))))), b)
