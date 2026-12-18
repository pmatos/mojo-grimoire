# An explicit copy keeps the literal type, which holds the text (#238).
def main():
    var c = "ab".copy()
    c = "cd"
