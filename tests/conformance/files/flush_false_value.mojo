def show(text: String, file: BorrowedFileDescriptor, now: Bool):
    print(text, file=file, end="", flush=now)

def main() raises:
    for now in [False, True]:
        var f = open("a.txt", "w")
        show("abc", f, now)
        _ = f.seek(0)
        f.write("X")
        print(open("a.txt", "r").read())
        f^.close()
